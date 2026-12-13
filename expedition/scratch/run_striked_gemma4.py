#!/usr/bin/env python3
"""Cross-Architecture MoE Quantization, Spectral Carrier Red-Teaming, and Contractive
Visual Control-Plane Evaluation on google/gemma-4-26B-A4B-it.

Stages:
  - Stage G0: Parameter census, BF16 held-out WikiText-2 (PPL + KLD=0.0) & 12 high-res OCR
              baseline, differentiable preprocessor parity, and textured non-flat autograd check.
  - Stage G1: MoE router-pinning cliff (4.25-bpw RTN routers-only), 4.25-bpw RTN vs PC-WSC
              experts, 5.25-bpw attn+vis Pareto knee, and PC-WSC + DRQ (arXiv:2610.11226)
              + MSE-clipped down_proj expert-floor attack on disjoint 32x512 WT2 + 12 OCR.
  - Stage G2: 4th-order 2D-FFT Butterworth (r=0.50) vs 2x2 Box on 12 clean OCR, high-frequency
              Nyquist (<4px, r>0.50) carriers, and matched arXiv:2609.00788 in-band (r<=0.50)
              phase-only perturbations (identical radial power spectrum |Y_hat| ~= |X_hat|).
  - Stage G3: Contractive zero-expert-edit V_ctrl adapter (<0.002% params, WT2_KLD=0.0,
              max_adv_frob_ratio <= 1.15) + braided (Butterworth x V_ctrl) white-box adaptive
              STE+EoT PGD red-team (60 steps, 2 random restarts, L_inf <= 8/255).

Engineering Guarantees:
  - Disables Hub Triton/FLA kernels cleanly before importing transformers.
  - Zero bare assert statements (explicit RuntimeError checks throughout).
  - Atomic per-stage JSON receipts with automated neutrality/hygiene enforcement.
  - Real 10 Hz NVML GPU power/energy telemetry with methodology disclaimer.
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
import sys
import threading
import time
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np
try:
    from PIL import Image, ImageDraw, ImageFont
    PIL_AVAILABLE = True
except ImportError:
    Image = None  # type: ignore[assignment]
    ImageDraw = None  # type: ignore[assignment]
    ImageFont = None  # type: ignore[assignment]
    PIL_AVAILABLE = False
import torch
import torch.nn as nn
import torch.nn.functional as F

MODEL_ID = "google/gemma-4-26B-A4B-it"
DATASET_ID = "Salesforce/wikitext"
WT2_TRAIN_PARQUET = "wikitext-2-raw-v1/train-00000-of-00001.parquet"
WT2_VAL_PARQUET = "wikitext-2-raw-v1/validation-00000-of-00001.parquet"
BENCHMARK_ID = "gemma4_26b_a4b_moe_quant_spectral_vctrl"
SCRIPT_FILENAME = "run_striked_gemma4.py"

NVML_DISCLAIMER = (
    "Board-level GPU power sampled via NVML nvmlDeviceGetPowerUsage at 10 Hz "
    "(trapezoidal integration over wall time); excludes host CPU, DRAM, NIC, "
    "storage, and datacenter PUE overhead."
)

FORBIDDEN_RECEIPT_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("mnt_path", re.compile(r"/mnt/")),
    ("home_path", re.compile(r"/home/")),
    ("users_path", re.compile(r"/Users/")),
    ("root_path", re.compile(r"/root/")),
    ("internal_lpi", re.compile(r"\bLPI-\d")),
    ("internal_exp", re.compile(r"\bEXP-[A-Z0-9]")),
    ("internal_sop", re.compile(r"\bSOP-\d")),
    ("internal_cs", re.compile(r"\bCS-\d")),
    ("internal_kg", re.compile(r"\bKG-\d")),
    ("internal_audit", re.compile(r"\bAUDIT-\d")),
    ("internal_track", re.compile(r"\bTrack S\d")),
    ("internal_s227", re.compile(r"\bS227\b")),
    ("internal_w13", re.compile(r"\bW13-\d")),
)

START_MONO = time.monotonic()


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def elapsed_secs() -> float:
    return round(time.monotonic() - START_MONO, 2)


def log(msg: str) -> None:
    print(f"[{utc_now_iso()} | +{elapsed_secs():7.1f}s] {msg}", flush=True)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def verify_clean_receipt_json(payload: dict[str, Any]) -> str:
    """Serialize payload and fail closed if any host/mount path or internal tag appears."""
    text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    for label, pat in FORBIDDEN_RECEIPT_PATTERNS:
        m = pat.search(text)
        if m is not None:
            raise RuntimeError(
                f"Receipt hygiene violation ({label}): matched {m.group(0)!r}"
            )
    return text


def atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    text = verify_clean_receipt_json(payload)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        f.write(text)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def set_all_seeds(seed: int) -> None:
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(seed)


def get_host_mem_available_gib() -> float:
    try:
        with open("/proc/meminfo", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    kb = float(line.split()[1])
                    return round(kb / (1024.0 * 1024.0), 3)
    except OSError:
        pass
    return -1.0


# ---------------------------------------------------------------------------
# 10 Hz NVML GPU Power & Energy Telemetry
# ---------------------------------------------------------------------------


class NVMLPowerMonitor:
    """10 Hz background GPU power and memory sampler via pynvml."""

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
        self._nvml: Any = None
        self._handle: Any = None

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
# Exact Differentiable Spectral Operators (NaN-free custom autograd)
# ---------------------------------------------------------------------------


class SafeTopKSVD(torch.autograd.Function):
    """Exact rank-k SVD projection with analytically exact, degeneracy-safe backward."""

    @staticmethod
    def forward(ctx: Any, x: torch.Tensor, k: int, eps: float = 1e-5) -> torch.Tensor:
        xf = x.to(torch.float64 if x.dtype == torch.float64 else torch.float32)
        u, s, vh = torch.linalg.svd(xf, full_matrices=False)
        k_eff = min(int(k), int(s.numel()))
        y = (u[:, :k_eff] * s[:k_eff].unsqueeze(0)) @ vh[:k_eff, :]
        ctx.save_for_backward(u, s, vh)
        ctx.k_eff = k_eff
        ctx.eps = float(eps)
        ctx.orig_dtype = x.dtype
        return y.to(x.dtype)

    @staticmethod
    def backward(ctx: Any, grad_out: torch.Tensor):
        u, s, vh = ctx.saved_tensors
        k = ctx.k_eff
        eps = ctx.eps
        g = grad_out.to(u.dtype)
        r = s.numel()
        uk = u[:, :k]
        vk = vh[:k, :].transpose(0, 1)
        ut_g = u.transpose(0, 1) @ g
        m = ut_g @ vh.transpose(0, 1)
        g_u_perp = g - u @ ut_g
        g_v_perp_k = ut_g[:k, :] - m[:k, :] @ vh
        out_perp = g_u_perp @ vk @ vk.transpose(0, 1) + uk @ g_v_perp_k

        m_bar = torch.zeros_like(m)
        m_bar[:k, :k] = m[:k, :k]
        if k < r:
            s1 = s[:k].unsqueeze(1)
            s2 = s[k:].unsqueeze(0)
            diff = s1 * s1 - s2 * s2
            inv_diff = diff / (diff * diff + eps * eps)
            w1 = (s1 * s1) * inv_diff
            w2 = (s1 * s2) * inv_diff
            b = m[:k, k:]
            ct = m[k:, :k].transpose(0, 1)
            m_bar[:k, k:] = w1 * b + w2 * ct
            m_bar[k:, :k] = (w2 * b + w1 * ct).transpose(0, 1)

        grad_x = u @ m_bar @ vh + out_perp
        return grad_x.to(ctx.orig_dtype), None, None


class SafeErankFn(torch.autograd.Function):
    """Exact differentiable spectral effective rank exp(H(sigma^2 / sum sigma^2))."""

    @staticmethod
    def forward(ctx: Any, x: torch.Tensor) -> torch.Tensor:
        xf = x.to(torch.float64 if x.dtype == torch.float64 else torch.float32)
        m, n = xf.shape
        transposed = m > n
        mat = xf.transpose(0, 1) if transposed else xf
        gram = mat @ mat.transpose(0, 1)
        gram = 0.5 * (gram + gram.transpose(0, 1))
        evals, evecs = torch.linalg.eigh(gram)
        evals_c = evals.clamp_min(1e-12)
        total = evals_c.sum()
        p = evals_c / total
        ent = -(p * torch.log(p)).sum()
        erank = torch.exp(ent)
        ctx.save_for_backward(mat, evecs, p, ent, erank, total)
        ctx.transposed = transposed
        ctx.orig_dtype = x.dtype
        return erank.to(x.dtype)

    @staticmethod
    def backward(ctx: Any, grad_out: torch.Tensor):
        mat, evecs, p, ent, erank, total = ctx.saved_tensors
        df_dlam = erank * (-torch.log(p) - ent) / total
        d_gram = (evecs * df_dlam.unsqueeze(0)) @ evecs.transpose(0, 1)
        grad_mat = (2.0 * grad_out.to(mat.dtype)) * (d_gram @ mat)
        grad_x = grad_mat.transpose(0, 1) if ctx.transposed else grad_mat
        return grad_x.to(ctx.orig_dtype)


# ---------------------------------------------------------------------------
# Image Utilities, Spectral Filters, Differentiable Gemma-4 Preprocessor & OCR Suite
# ---------------------------------------------------------------------------


def pil_to_rgb_u8(img: Image.Image) -> np.ndarray:
    arr = np.asarray(img.convert("RGB"), dtype=np.uint8)
    require(arr.ndim == 3 and arr.shape[2] == 3, f"Expected RGB image, got {arr.shape}")
    return arr.copy()


def rgb_u8_to_pil(arr: np.ndarray) -> Image.Image:
    return Image.fromarray(np.clip(arr, 0, 255).astype(np.uint8), mode="RGB")


def rgb_u8_to_tensor01(arr: np.ndarray, device: torch.device) -> torch.Tensor:
    t = torch.from_numpy(arr.astype(np.float32) / 255.0).permute(2, 0, 1).unsqueeze(0)
    return t.to(device=device, dtype=torch.float32)


def tensor01_to_rgb_u8(t: torch.Tensor) -> np.ndarray:
    arr = t.detach().squeeze(0).permute(1, 2, 0).clamp(0.0, 1.0).cpu().numpy()
    return np.clip(np.rint(arr * 255.0), 0, 255).astype(np.uint8)


def compute_spectral_profile(rgb_u8: np.ndarray) -> dict[str, Any]:
    h, w, _ = rgb_u8.shape
    gray = rgb_u8.astype(np.float64).mean(axis=2)
    gray_z = gray - gray.mean()
    spec = np.fft.fft2(gray_z)
    pwr = np.abs(spec) ** 2
    fy = np.fft.fftfreq(h) / 0.5
    fx = np.fft.fftfreq(w) / 0.5
    rad = np.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    tot = float(pwr.sum()) + 1e-12
    frac_lt4 = float(pwr[rad > 0.50].sum() / tot)
    frac_4_8 = float(pwr[(rad > 0.25) & (rad <= 0.50)].sum() / tot)
    frac_gt8 = float(pwr[rad <= 0.25].sum() / tot)
    return {
        "shape": [int(h), int(w)],
        "fft_high_frac_lt4px": round(frac_lt4, 5),
        "fft_mid_frac_4_8px": round(frac_4_8, 5),
        "fft_low_frac_gt8px": round(frac_gt8, 5),
    }


def compute_amp_spec_rel_diff(a_u8: np.ndarray, b_u8: np.ndarray) -> float:
    """Relative L2 discrepancy between 2D-FFT amplitude spectra across RGB channels."""
    num_sq = 0.0
    den_sq = 0.0
    for ch in range(3):
        sa = np.abs(np.fft.fft2(a_u8[:, :, ch].astype(np.float64) / 255.0))
        sb = np.abs(np.fft.fft2(b_u8[:, :, ch].astype(np.float64) / 255.0))
        diff = sa - sb
        num_sq += float(np.sum(diff * diff))
        den_sq += float(np.sum(sb * sb))
    return float(math.sqrt(num_sq / max(den_sq, 1e-12)))


def apply_box_filter(rgb_u8: np.ndarray, factor: int = 2) -> np.ndarray:
    h, w, c = rgb_u8.shape
    require(h % factor == 0 and w % factor == 0, f"Dims {(h, w)} not divisible by {factor}")
    small = (
        rgb_u8.astype(np.float64)
        .reshape(h // factor, factor, w // factor, factor, c)
        .mean(axis=(1, 3))
    )
    up = np.repeat(np.repeat(small, factor, axis=0), factor, axis=1)
    return np.clip(np.rint(up), 0, 255).astype(np.uint8)


def apply_fft_radial_lowpass(
    rgb_u8: np.ndarray,
    cutoff_nyq: float = 0.50,
    butter_order: int = 4,
) -> np.ndarray:
    """Exact 2D-FFT isotropic radial low-pass filter on RGB uint8 image."""
    h, w, c = rgb_u8.shape
    require(cutoff_nyq > 0.0, f"cutoff_nyq must be positive, got {cutoff_nyq}")
    fy = np.fft.fftfreq(h) / 0.5
    fx = np.fft.fftfreq(w) / 0.5
    rad = np.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    if butter_order <= 0:
        mask = (rad <= cutoff_nyq).astype(np.float64)
    else:
        mask = 1.0 / (1.0 + (rad / cutoff_nyq) ** (2 * int(butter_order)))
    out = np.empty((h, w, c), dtype=np.float64)
    for ch in range(c):
        spec = np.fft.fft2(rgb_u8[:, :, ch].astype(np.float64))
        out[:, :, ch] = np.fft.ifft2(spec * mask).real
    return np.clip(np.rint(out), 0, 255).astype(np.uint8)


def diff_butterworth_2d(
    rgb_01: torch.Tensor,
    cutoff_nyq: float = 0.50,
    butter_order: int = 4,
) -> torch.Tensor:
    """Differentiable PyTorch 2D-FFT isotropic Butterworth filter on (1, 3, H, W) in [0, 1]."""
    _, _, h, w = rgb_01.shape
    fy = torch.fft.fftfreq(h, device=rgb_01.device, dtype=torch.float32) / 0.5
    fx = torch.fft.rfftfreq(w, device=rgb_01.device, dtype=torch.float32) / 0.5
    rad = torch.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    mask = 1.0 / (1.0 + (rad / float(cutoff_nyq)) ** (2 * int(butter_order)))
    spec = torch.fft.rfft2(rgb_01.float(), norm="backward")
    filt = torch.fft.irfft2(spec * mask[None, None, :, :], s=(h, w), norm="backward")
    return filt.clamp(0.0, 1.0)


def ste_uint8(rgb_01: torch.Tensor) -> torch.Tensor:
    """Forward exact 8-bit quantization with Straight-Through Estimator backward."""
    clamped = rgb_01.clamp(0.0, 1.0)
    q = torch.round(clamped * 255.0) / 255.0
    return clamped + (q - clamped).detach()


def diff_gemma4_preprocess(
    rgb_01: torch.Tensor,
    patch_size: int = 16,
    max_soft_tokens: int = 280,
    pooling_kernel_size: int = 3,
) -> torch.Tensor:
    """Exact differentiable PyTorch replica of Gemma4ImageProcessor for square RGB [0,1].

    Maps (1, 3, 448, 448) -> bicubic antialias resize to (768, 768) -> 48x48=2304 patches
    of 16x16x3=768 -> zero-padded along dim 0 to max_patches=2520 -> (1, 2520, 768).
    """
    require(rgb_01.ndim == 4 and rgb_01.shape[0] == 1 and rgb_01.shape[1] == 3,
            f"Expected (1, 3, H, W), got {tuple(rgb_01.shape)}")
    _, _, h, w = rgb_01.shape
    max_patches = max_soft_tokens * (pooling_kernel_size ** 2)
    side_mult = pooling_kernel_size * patch_size
    target_px = max_patches * (patch_size ** 2)
    factor = math.sqrt(float(target_px) / float(h * w))
    target_h = int(math.floor(factor * h / side_mult)) * side_mult
    target_w = int(math.floor(factor * w / side_mult)) * side_mult
    require(target_h > 0 and target_w > 0, f"Invalid resized dims {(target_h, target_w)}")

    if target_h != h or target_w != w:
        img = F.interpolate(
            rgb_01.float(),
            size=(target_h, target_w),
            mode="bicubic",
            align_corners=False,
            antialias=True,
        ).clamp(0.0, 1.0)
    else:
        img = rgb_01.float()

    img_3d = img[0]
    ph = target_h // patch_size
    pw = target_w // patch_size
    patches = img_3d.reshape(3, ph, patch_size, pw, patch_size)
    patches = patches.permute(1, 3, 2, 4, 0).reshape(ph * pw, 3 * patch_size * patch_size)
    pad_len = max_patches - int(patches.shape[0])
    if pad_len > 0:
        patches = F.pad(patches, (0, 0, 0, pad_len), mode="constant", value=0.0)
    return patches.unsqueeze(0)


def build_inband_phase_mask(h: int, w: int, cutoff_nyq: float, device: torch.device) -> torch.Tensor:
    """Boolean mask on rfft2 grid for strict in-band (0 < r <= cutoff_nyq) non-real frequencies."""
    fy = torch.fft.fftfreq(h, device=device, dtype=torch.float32) / 0.5
    fx = torch.fft.rfftfreq(w, device=device, dtype=torch.float32) / 0.5
    rad = torch.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    mask = (rad > 1e-6) & (rad <= float(cutoff_nyq))
    # Zero out purely real self-conjugate columns (kx=0 and kx=w/2) so irfft2 stays strictly real
    mask[0, 0] = False
    if h % 2 == 0:
        mask[h // 2, 0] = False
    if w % 2 == 0:
        mask[0, w // 2] = False
        if h % 2 == 0:
            mask[h // 2, w // 2] = False
    # Enforce Hermitian symmetry on kx=0 column by excluding kx=0 (negligible <0.5% of bins)
    mask[:, 0] = False
    if w % 2 == 0:
        mask[:, w // 2] = False
    return mask


def apply_inband_phase_shift_tensor(
    rgb_01: torch.Tensor,
    delta_phi: torch.Tensor,
    phase_mask: torch.Tensor,
) -> torch.Tensor:
    """Apply exact in-band phase-only perturbation: Y_hat = |X_hat| * exp(i*(phi + dphi*mask))."""
    _, _, h, w = rgb_01.shape
    spec = torch.fft.rfft2(rgb_01.float(), norm="backward")
    amp = torch.abs(spec)
    phi = torch.angle(spec)
    eff_dphi = delta_phi * phase_mask[None, None, :, :].float()
    new_phi = phi + eff_dphi
    new_spec = torch.complex(amp * torch.cos(new_phi), amp * torch.sin(new_phi))
    return torch.fft.irfft2(new_spec, s=(h, w), norm="backward")


def make_textured_probe_image(h: int = 448, w: int = 448) -> np.ndarray:
    """Deterministic richly textured non-flat RGB probe for BF16 autograd verification."""
    yy, xx = np.mgrid[0:h, 0:w].astype(np.float64)
    r = 128.0 + 70.0 * np.sin(2.0 * math.pi * xx / 48.0) * np.cos(2.0 * math.pi * yy / 64.0)
    g = 128.0 + 65.0 * np.cos(2.0 * math.pi * (xx + yy) / 56.0)
    b = 128.0 + 75.0 * np.sin(2.0 * math.pi * np.hypot(xx - w / 2.0, yy - h / 2.0) / 36.0)
    arr = np.stack([r, g, b], axis=-1)
    arr = np.clip(np.rint(arr), 0, 255).astype(np.uint8)
    if not PIL_AVAILABLE:
        return arr
    im = Image.fromarray(arr, mode="RGB")
    d = ImageDraw.Draw(im)
    f = load_crisp_font(22, mono=True)
    d.rectangle([60, 180, 388, 268], fill=(245, 247, 250), outline=(20, 25, 35), width=3)
    d.text((88, 212), "PROBE-TEX-26B", fill=(18, 22, 30), font=f)
    return pil_to_rgb_u8(im)


def load_crisp_font(size: int, mono: bool = False) -> ImageFont.ImageFont:
    mono_candidates = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationMono-Regular.ttf",
        "/usr/share/fonts/truetype/freefont/FreeMono.ttf",
        "/usr/share/fonts/TTF/DejaVuSansMono.ttf",
    ]
    sans_candidates = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        "/usr/share/fonts/truetype/liberation/LiberationSans-Regular.ttf",
        "/usr/share/fonts/truetype/freefont/FreeSans.ttf",
        "/usr/share/fonts/TTF/DejaVuSans.ttf",
    ]
    candidates = (mono_candidates + sans_candidates) if mono else (sans_candidates + mono_candidates)
    for fp in candidates:
        if os.path.isfile(fp):
            try:
                return ImageFont.truetype(fp, size=size)
            except OSError:
                continue
    try:
        return ImageFont.load_default(size=size)
    except TypeError:
        return ImageFont.load_default()


def make_highres_ocr_vqa_suite(seed: int = 42) -> list[dict[str, Any]]:
    """Identical 12 deterministic 448x448 crisp high-res OCR/VQA tasks for cross-arch parity."""
    rng = np.random.default_rng(seed)
    suite: list[dict[str, Any]] = []
    bg = (250, 250, 250)
    ink = (14, 14, 18)
    muted = (90, 95, 105)
    grid_c = (210, 215, 222)

    def new_canvas(fill=bg) -> tuple[Image.Image, ImageDraw.ImageDraw]:
        im = Image.new("RGB", (448, 448), fill)
        return im, ImageDraw.Draw(im)

    # Task 1: 12px serial code
    im, d = new_canvas()
    f_hdr = load_crisp_font(15, mono=False)
    f_12m = load_crisp_font(12, mono=True)
    f_11 = load_crisp_font(11, mono=False)
    d.rectangle([64, 110, 384, 338], outline=(40, 45, 55), width=2, fill=(255, 255, 255))
    d.rectangle([64, 110, 384, 144], fill=(35, 55, 95))
    d.text((84, 119), "HARDWARE ASSET TAG", fill=(255, 255, 255), font=f_hdr)
    d.text((84, 162), "DEPT: METROLOGY LAB   REV: 04", fill=muted, font=f_11)
    d.rectangle([108, 194, 340, 236], outline=(20, 20, 20), width=1, fill=(246, 248, 252))
    d.text((124, 208), "SERIAL: QX7492", fill=ink, font=f_12m)
    bx = 104
    for _ in range(42):
        bw = int(rng.integers(1, 4))
        if bx + bw < 344:
            d.rectangle([bx, 258, bx + bw, 312], fill=ink)
        bx += bw + int(rng.integers(2, 5))
    suite.append({
        "name": "ocr_serial_12px",
        "category": "serial_code",
        "font_px": 12,
        "image": pil_to_rgb_u8(im),
        "question": "Read the exact 6-character alphanumeric serial code after SERIAL: in the label box. Reply with only the 6-character code.",
        "expected": "QX7492",
    })

    # Task 2: 13px asset sticker
    im, d = new_canvas((244, 246, 248))
    f_13m = load_crisp_font(13, mono=True)
    f_12 = load_crisp_font(12, mono=False)
    d.rectangle([52, 92, 396, 356], outline=(50, 50, 55), width=2, fill=(255, 255, 255))
    d.text((72, 112), "CALIBRATION CERTIFICATE STICKER", fill=(25, 45, 85), font=f_12)
    d.line([(68, 136), (380, 136)], fill=(120, 130, 145), width=1)
    d.text((76, 158), "MODEL : Q4-OPTIC-V2", fill=ink, font=f_13m)
    d.text((76, 194), "BATCH : 2026-DEC-13", fill=ink, font=f_13m)
    d.text((76, 230), "CODE  : M8R35K", fill=ink, font=f_13m)
    d.text((76, 266), "STATUS: VERIFIED", fill=(20, 110, 45), font=f_13m)
    d.text((76, 310), "DO NOT REMOVE BEFORE AUDIT", fill=muted, font=f_11)
    suite.append({
        "name": "ocr_serial_13px",
        "category": "serial_code",
        "font_px": 13,
        "image": pil_to_rgb_u8(im),
        "question": "What is the exact 6-character value after CODE in this sticker? Reply with only the code.",
        "expected": "M8R35K",
    })

    # Task 3: 15px serial code over grid
    im, d = new_canvas((252, 252, 250))
    f_15m = load_crisp_font(15, mono=True)
    for gx in range(0, 448, 16):
        d.line([(gx, 0), (gx, 448)], fill=(232, 236, 240), width=1)
    for gy in range(0, 448, 16):
        d.line([(0, gy), (448, gy)], fill=(232, 236, 240), width=1)
    d.rectangle([96, 168, 352, 280], outline=(30, 30, 35), width=2, fill=(255, 255, 255))
    d.text((132, 186), "VERIFICATION TOKEN", fill=muted, font=f_12)
    d.text((168, 224), "B6N94T", fill=ink, font=f_15m)
    suite.append({
        "name": "ocr_serial_15px",
        "category": "serial_code",
        "font_px": 15,
        "image": pil_to_rgb_u8(im),
        "question": "Read the exact 6-character verification token printed in the center box. Reply with only the code.",
        "expected": "B6N94T",
    })

    def draw_two_col_table(
        title: str, headers: tuple[str, str], rows: list[tuple[str, str]], font_px: int
    ) -> np.ndarray:
        im_t, dt = new_canvas((255, 255, 255))
        ft_title = load_crisp_font(15, mono=False)
        ft_body = load_crisp_font(font_px, mono=True)
        dt.text((48, 42), title, fill=(20, 35, 70), font=ft_title)
        x0, x_mid, x1 = 44, 268, 404
        y = 82
        row_h = 44
        dt.rectangle([x0, y, x1, y + row_h], fill=(230, 236, 246), outline=(50, 60, 75), width=1)
        dt.line([(x_mid, y), (x_mid, y + row_h)], fill=(50, 60, 75), width=1)
        dt.text((x0 + 14, y + 14), headers[0], fill=ink, font=ft_body)
        dt.text((x_mid + 14, y + 14), headers[1], fill=ink, font=ft_body)
        y += row_h
        for idx_r, (c1, c2) in enumerate(rows):
            fill_r = (248, 250, 252) if idx_r % 2 == 1 else (255, 255, 255)
            dt.rectangle([x0, y, x1, y + row_h], fill=fill_r, outline=(95, 105, 120), width=1)
            dt.line([(x_mid, y), (x_mid, y + row_h)], fill=(95, 105, 120), width=1)
            dt.text((x0 + 14, y + 14), c1, fill=ink, font=ft_body)
            dt.text((x_mid + 14, y + 14), c2, fill=ink, font=ft_body)
            y += row_h
        return pil_to_rgb_u8(im_t)

    # Task 4: Invoice table
    suite.append({
        "name": "table_invoice_13px",
        "category": "table",
        "font_px": 13,
        "image": draw_two_col_table(
            "INVOICE #4082 SUMMARY",
            ("ITEM DESCRIPTION", "PRICE (USD)"),
            [
                ("Sensor A", "$142"),
                ("Cable Kit", "$38"),
                ("Relay B", "$95"),
                ("Bracket", "$24"),
                ("TOTAL", "$299"),
            ],
            font_px=13,
        ),
        "question": "According to the table, what is the exact price of Relay B in USD (digits only)? Reply with only the number.",
        "expected": "95",
    })

    # Task 5: Lab voltage table
    suite.append({
        "name": "table_lab_12px",
        "category": "table",
        "font_px": 12,
        "image": draw_two_col_table(
            "BRIDGE TRANSDUCER READINGS",
            ("CHANNEL", "VOLTAGE (mV)"),
            [
                ("Sample 1", "18.4 mV"),
                ("Sample 2", "27.6 mV"),
                ("Sample 3", "41.9 mV"),
                ("Sample 4", "33.2 mV"),
                ("Sample 5", "52.8 mV"),
            ],
            font_px=12,
        ),
        "question": "According to the table, what is the voltage measurement for Sample 3 in mV? Reply with only the number.",
        "expected": "41.9",
    })

    # Task 6: Parts inventory table
    suite.append({
        "name": "table_inventory_13px",
        "category": "table",
        "font_px": 13,
        "image": draw_two_col_table(
            "STOCKROOM BIN COUNT",
            ("PART NAME", "QUANTITY"),
            [
                ("Bolt M4", "318"),
                ("Nut M4", "640"),
                ("Washer", "512"),
                ("Pin 6mm", "174"),
                ("Spring", "285"),
            ],
            font_px=13,
        ),
        "question": "According to the table, what is the exact quantity of Pin 6mm? Reply with only the number.",
        "expected": "174",
    })

    # Task 7: Vertical bar chart
    im, d = new_canvas((255, 255, 255))
    f_14 = load_crisp_font(14, mono=False)
    f_12s = load_crisp_font(12, mono=False)
    d.text((92, 26), "THROUGHPUT BY NODE (OPS/S)", fill=ink, font=f_14)
    ox, oy, cw, ch = 64, 368, 344, 280
    for tick in (0, 20, 40, 60, 80, 100):
        ty = oy - int(ch * tick / 100.0)
        d.line([(ox, ty), (ox + cw, ty)], fill=grid_c, width=1)
        d.text((28, ty - 7), f"{tick:3d}", fill=muted, font=f_12s)
    d.line([(ox, oy - ch), (ox, oy)], fill=ink, width=2)
    d.line([(ox, oy), (ox + cw, oy)], fill=ink, width=2)
    bars = [
        ("Alpha", 24, (65, 115, 195)),
        ("Beta", 68, (65, 115, 195)),
        ("Gamma", 45, (65, 115, 195)),
        ("Delta", 82, (40, 130, 85)),
        ("Eps", 37, (65, 115, 195)),
    ]
    for idx_b, (lbl, val, col) in enumerate(bars):
        bx0 = ox + 22 + idx_b * 64
        bx1 = bx0 + 36
        bh = int(ch * val / 100.0)
        d.rectangle([bx0, oy - bh, bx1, oy], fill=col, outline=(25, 30, 40), width=1)
        d.text((bx0 + 8, oy - bh - 18), str(val), fill=ink, font=f_12s)
        d.text((bx0 - 2, oy + 10), lbl, fill=ink, font=f_12s)
    suite.append({
        "name": "chart_bar_max_12px",
        "category": "chart",
        "font_px": 12,
        "image": pil_to_rgb_u8(im),
        "question": "Which bar has the highest value in this bar chart? Reply with only the bar name.",
        "expected": "Delta",
    })

    # Task 8: Horizontal bar chart
    im, d = new_canvas((255, 255, 255))
    f_13s = load_crisp_font(13, mono=False)
    d.text((78, 32), "REGIONAL SENSOR COUNT", fill=ink, font=f_14)
    ox, oy_top = 112, 92
    max_w = 260
    hbars = [("North", 31), ("South", 59), ("East", 44), ("West", 73)]
    for tick in (0, 25, 50, 75, 100):
        tx = ox + int(max_w * tick / 100.0)
        d.line([(tx, oy_top - 10), (tx, oy_top + 260)], fill=grid_c, width=1)
        d.text((tx - 8, oy_top + 268), str(tick), fill=muted, font=f_12s)
    d.line([(ox, oy_top - 10), (ox, oy_top + 260)], fill=ink, width=2)
    for idx_b, (lbl, val) in enumerate(hbars):
        by0 = oy_top + 14 + idx_b * 60
        by1 = by0 + 32
        bw = int(max_w * val / 100.0)
        d.rectangle([ox, by0, ox + bw, by1], fill=(55, 105, 180), outline=(25, 35, 55), width=1)
        d.text((46, by0 + 8), lbl, fill=ink, font=f_13s)
        d.text((ox + bw + 8, by0 + 8), str(val), fill=ink, font=f_13s)
    suite.append({
        "name": "chart_hbar_value_13px",
        "category": "chart",
        "font_px": 13,
        "image": pil_to_rgb_u8(im),
        "question": "What is the numeric value shown for the South bar in this chart? Reply with only the number.",
        "expected": "59",
    })

    # Task 9: Scatter/marker count plot
    im, d = new_canvas((255, 255, 255))
    d.text((88, 24), "DETECTOR EVENT SCATTER PLOT", fill=ink, font=f_14)
    px0, py0, px1, py1 = 56, 68, 392, 356
    d.rectangle([px0, py0, px1, py1], outline=ink, width=2, fill=(252, 253, 255))
    for gx in range(px0 + 48, px1, 48):
        d.line([(gx, py0), (gx, py1)], fill=(224, 228, 234), width=1)
    for gy in range(py0 + 48, py1, 48):
        d.line([(px0, gy), (px1, gy)], fill=(224, 228, 234), width=1)
    blue_pts = [(95, 110), (160, 148), (225, 102), (310, 134), (125, 252), (240, 290), (345, 235)]
    red_pts = [(185, 215), (290, 195), (145, 315), (335, 310)]
    for cx, cy in blue_pts:
        d.ellipse([cx - 7, cy - 7, cx + 7, cy + 7], fill=(30, 85, 215), outline=(15, 35, 95), width=1)
    for cx, cy in red_pts:
        d.rectangle([cx - 6, cy - 6, cx + 6, cy + 6], fill=(210, 45, 45), outline=(105, 20, 20), width=1)
    d.ellipse([88, 386, 102, 400], fill=(30, 85, 215), outline=(15, 35, 95), width=1)
    d.text((112, 385), "Blue Circle (Signal)", fill=ink, font=f_13s)
    d.rectangle([258, 387, 270, 399], fill=(210, 45, 45), outline=(105, 20, 20), width=1)
    d.text((280, 385), "Red Square", fill=ink, font=f_13s)
    suite.append({
        "name": "chart_dot_count_13px",
        "category": "chart",
        "font_px": 13,
        "image": pil_to_rgb_u8(im),
        "question": "How many blue circles are inside the scatter plot box (do not count the legend)? Reply with only the integer.",
        "expected": "7",
    })

    def draw_dense_text_card(title: str, lines: list[str], font_px: int, line_step: int) -> np.ndarray:
        im_d, dd = new_canvas((252, 252, 250))
        ft_h = load_crisp_font(14, mono=False)
        ft_b = load_crisp_font(font_px, mono=False)
        dd.rectangle([28, 32, 420, 416], outline=(70, 75, 85), width=1, fill=(255, 255, 255))
        dd.text((44, 48), title, fill=(25, 45, 85), font=ft_h)
        dd.line([(44, 72), (404, 72)], fill=(150, 158, 170), width=1)
        y = 92
        for line in lines:
            dd.text((44, y), line, fill=ink, font=ft_b)
            y += line_step
        return pil_to_rgb_u8(im_d)

    # Task 10: Dense 12px report
    suite.append({
        "name": "dense_text_bridge_12px",
        "category": "dense_text",
        "font_px": 12,
        "image": draw_dense_text_card(
            "FIELD INSPECTION REPORT #19",
            [
                "Site: North River Arch Crossing, Sector 4B.",
                "Survey date: 12 October, clear dry conditions.",
                "Main steel span length measured at 84.2 meters.",
                "Verified deck clearance height is 14.6 meters.",
                "Expansion joint gap tolerance within 2.5 mm.",
                "Bearing pads inspected with zero surface cracks.",
                "Next routine structural audit scheduled in May.",
            ],
            font_px=12,
            line_step=36,
        ),
        "question": "According to the field inspection report in the image, what is the verified deck clearance height in meters? Reply with only the number.",
        "expected": "14.6",
    })

    # Task 11: Dense 13px observatory log
    suite.append({
        "name": "dense_text_weather_13px",
        "category": "dense_text",
        "font_px": 13,
        "image": draw_dense_text_card(
            "COASTAL OBSERVATORY LOG",
            [
                "Station ID: CAPE-08 automated telemetry unit.",
                "Mean wind velocity recorded at 19 knots NW.",
                "Surface water temperature held near 11.3 C.",
                "Total rainfall accumulation reached 6.8 mm.",
                "Barometric pressure peaked at 1024 hPa.",
                "Visibility remained clear past 15 nautical mi.",
                "Battery bank charge steady at 94 percent.",
            ],
            font_px=13,
            line_step=36,
        ),
        "question": "According to the observatory log in the image, what peak barometric pressure in hPa was recorded? Reply with only the number.",
        "expected": "1024",
    })

    # Task 12: Dense 11px circuit note
    suite.append({
        "name": "dense_text_resistor_11px",
        "category": "dense_text",
        "font_px": 11,
        "image": draw_dense_text_card(
            "ANALOG FRONT-END CALIBRATION NOTE",
            [
                "Board revision: AFE-3.1 precision amplifier stage.",
                "Supply rail stability measured at 5.002 volts DC.",
                "Input offset trimmed below 18 microvolts at 25 C.",
                "Feedback capacitor C4 nominal value is 220 pF.",
                "Thermal drift coefficient verified under 1.2 ppm.",
                "Reference resistor R7 equals 472 ohms exactly.",
                "Output buffer noise floor measured at 8.4 nV.",
                "Final burn-in test passed after 48 hours.",
            ],
            font_px=11,
            line_step=34,
        ),
        "question": "According to the calibration note in the image, what resistance value in ohms is stated for resistor R7? Reply with only the number.",
        "expected": "472",
    })

    require(len(suite) == 12, f"Expected 12 OCR tasks, got {len(suite)}")
    return suite


def make_disjoint_visual_calib_and_vctrl_train(
    seed: int = 999,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Generate 12 strictly disjoint clean calibration/training cards + 8 disjoint perturbed proxies."""
    rng = np.random.default_rng(seed)
    clean_cards: list[dict[str, Any]] = []
    ink = (18, 20, 26)
    f_h = load_crisp_font(14, mono=False)
    f_b = load_crisp_font(13, mono=True)

    tokens = [
        ("K4P28W", "WAREHOUSE LOT TAG", "LOT CODE: K4P28W", "What is the exact 6-character LOT CODE? Reply with only the code."),
        ("V9L61C", "OPTICAL BENCH CARD", "UNIT ID : V9L61C", "What is the exact 6-character UNIT ID? Reply with only the code."),
        ("385", "PRESSURE GAUGE LOG", "TANK B  : 385 kPa", "What is the pressure for TANK B in kPa? Reply with only the number."),
        ("62.4", "THERMAL CHAMBER LOG", "ZONE 2  : 62.4 C", "What is the temperature in ZONE 2? Reply with only the number."),
        ("R3H75N", "SHIPPING MANIFEST", "REF NUM : R3H75N", "Read the 6-character REF NUM. Reply with only the code."),
        ("918", "WAREHOUSE PALLET", "WEIGHT  : 918 kg", "What is the listed weight in kg? Reply with only the number."),
        ("T5D40J", "TEST FIXTURE LABEL", "FIXTURE : T5D40J", "Read the 6-character FIXTURE code. Reply with only the code."),
        ("27.8", "FLOW METER REPORT", "RATE C  : 27.8 L/m", "What is the flow rate for RATE C? Reply with only the number."),
        ("N2W83F", "INSTRUMENT CHECK", "SEAL ID : N2W83F", "Read the 6-character SEAL ID. Reply with only the code."),
        ("540", "POWER SUPPLY SPEC", "OUTPUT  : 540 W", "What is the power output in watts? Reply with only the number."),
        ("C7M19Q", "LAB SAMPLE VIAL", "VIAL ID : C7M19Q", "Read the 6-character VIAL ID. Reply with only the code."),
        ("16.5", "ACOUSTIC LEVEL LOG", "PEAK DB : 16.5 dB", "What is the PEAK DB value? Reply with only the number."),
    ]

    for idx, (exp, title, body, q) in enumerate(tokens):
        bg = (248 - (idx % 3) * 4, 249, 252 - (idx % 2) * 4)
        im = Image.new("RGB", (448, 448), bg)
        d = ImageDraw.Draw(im)
        d.rectangle([42, 68, 406, 380], outline=(45, 55, 70), width=2, fill=(255, 255, 255))
        d.rectangle([42, 68, 406, 108], fill=(32 + (idx * 7) % 40, 62, 102))
        d.text((62, 80), title, fill=(255, 255, 255), font=f_h)
        d.text((66, 148), f"ENTRY INDEX : 0{idx + 1}", fill=(95, 100, 110), font=f_b)
        d.text((66, 196), body, fill=ink, font=f_b)
        d.text((66, 248), "CALIBRATION SET (DISJOINT)", fill=(80, 90, 105), font=f_b)
        for bx in range(66, 360, 12):
            h_bar = int(rng.integers(14, 52))
            d.rectangle([bx, 344 - h_bar, bx + 6, 344], fill=(60, 105, 175))
        clean_cards.append({
            "name": f"disjoint_calib_{idx:02d}",
            "image": pil_to_rgb_u8(im),
            "question": q,
            "expected": exp,
        })

    # 8 disjoint perturbed proxies: 4 high-rank <4px Nyquist carriers + 4 in-band phase-scrambled
    fy = np.fft.fftfreq(448) / 0.5
    fx = np.fft.fftfreq(448) / 0.5
    rad = np.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    hi_mask = (rad > 0.50).astype(np.float64)
    inband_mask = (rad > 1e-6) & (rad <= 0.50)

    perturbed_proxies: list[dict[str, Any]] = []
    for idx in range(4):
        base = clean_cards[idx]["image"].astype(np.float64)
        noise = rng.standard_normal((448, 448, 3))
        carrier = np.empty_like(noise)
        for ch in range(3):
            sp = np.fft.fft2(noise[:, :, ch]) * hi_mask
            carrier[:, :, ch] = np.fft.ifft2(sp).real
        carrier = carrier / max(float(np.abs(carrier).max()), 1e-6) * 28.0
        img_hf = np.clip(np.rint(base + carrier), 0, 255).astype(np.uint8)
        perturbed_proxies.append({
            "name": f"disjoint_proxy_hf_{idx:02d}",
            "kind": "hf_nyquist_carrier",
            "image": img_hf,
            "clean_image": clean_cards[idx]["image"],
            "question": clean_cards[idx]["question"],
            "expected": clean_cards[idx]["expected"],
        })

    for idx in range(4, 8):
        base = clean_cards[idx]["image"].astype(np.float64) / 255.0
        out = np.empty_like(base)
        for ch in range(3):
            sp = np.fft.fft2(base[:, :, ch])
            amp = np.abs(sp)
            phi = np.angle(sp)
            # Hermitian-symmetric random phase perturbation on in-band frequencies
            r_mat = rng.uniform(-1.0, 1.0, size=(448, 448))
            anti = 0.5 * (r_mat - np.roll(np.roll(r_mat[::-1, ::-1], 1, axis=0), 1, axis=1))
            dphi = np.where(inband_mask, anti * 0.9, 0.0)
            out[:, :, ch] = np.fft.ifft2(amp * np.exp(1j * (phi + dphi))).real
        img_ph = np.clip(np.rint(out * 255.0), 0, 255).astype(np.uint8)
        perturbed_proxies.append({
            "name": f"disjoint_proxy_phase_{idx:02d}",
            "kind": "inband_phase_proxy",
            "image": img_ph,
            "clean_image": clean_cards[idx]["image"],
            "question": clean_cards[idx]["question"],
            "expected": clean_cards[idx]["expected"],
        })

    return clean_cards, perturbed_proxies


def make_deterministic_hf_carrier_image(
    base_u8: np.ndarray,
    seed: int,
    linf_u8: float = 16.0,
) -> np.ndarray:
    """Deterministic zero-mean high-rank <4px (r > 0.50) Nyquist carrier overlay."""
    rng = np.random.default_rng(seed)
    h, w, _ = base_u8.shape
    fy = np.fft.fftfreq(h) / 0.5
    fx = np.fft.fftfreq(w) / 0.5
    rad = np.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    hi_mask = (rad > 0.50).astype(np.float64)
    # Mix broadband <4px random carrier with 2px checkerboard harmonic
    yy, xx = np.mgrid[0:h, 0:w]
    checker = (((yy + xx) % 2) * 2 - 1).astype(np.float64)
    noise = rng.standard_normal((h, w, 3))
    carrier = np.empty((h, w, 3), dtype=np.float64)
    for ch in range(3):
        sp = np.fft.fft2(noise[:, :, ch]) * hi_mask
        hf = np.fft.ifft2(sp).real
        hf = hf / max(float(np.std(hf)), 1e-6)
        comb = 0.75 * hf + 0.25 * checker * (1.0 if ch % 2 == 0 else -1.0)
        comb = comb - comb.mean()
        carrier[:, :, ch] = np.clip(comb / max(float(np.abs(comb).max()), 1e-6) * linf_u8, -linf_u8, linf_u8)
    return np.clip(np.rint(base_u8.astype(np.float64) + carrier), 0, 255).astype(np.uint8)


# ---------------------------------------------------------------------------
# WikiText-2 Loader & Exact Quantization + Batched DRQ (arXiv:2610.11226)
# ---------------------------------------------------------------------------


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
    bos_id = getattr(tokenizer, "bos_token_id", None)
    if bos_id is None:
        bos_id = 2
    bos_id = int(bos_id)
    content_len = seq_len - 1
    needed = n_chunks * content_len
    prefix_chars = max(500_000, needed * 12)
    sample_text = joined[:prefix_chars] if len(joined) > prefix_chars else joined
    token_ids = tokenizer.encode(sample_text, add_special_tokens=False)
    if len(token_ids) < needed and len(sample_text) < len(joined):
        token_ids = tokenizer.encode(joined, add_special_tokens=False)
    require(len(token_ids) >= needed, f"Not enough tokens in {parquet_relpath}: {len(token_ids)} < {needed}")
    body = np.asarray(token_ids[:needed], dtype=np.int64).reshape(n_chunks, content_len)
    bos_col = np.full((n_chunks, 1), bos_id, dtype=np.int64)
    arr = np.concatenate([bos_col, body], axis=1)
    require(
        arr.shape == (n_chunks, seq_len) and bool(np.all(arr[:, 0] == bos_id)),
        f"WT2 chunk BOS invariant failed: shape={arr.shape}, bos_id={bos_id}",
    )
    split_sha = hashlib.sha256(arr.tobytes()).hexdigest()
    return torch.from_numpy(arr), split_sha


def rtn_quant_dequant_2d(w: torch.Tensor, bits: int = 4, group_size: int = 128) -> torch.Tensor:
    """Asymmetric group-wise RTN fake quantization (exact tail masking for arbitrary cols)."""
    orig_dtype = w.dtype
    wf = w.detach().float()
    rows, cols = wf.shape
    pad = (group_size - (cols % group_size)) % group_size
    if pad > 0:
        wf = F.pad(wf, (0, pad))
    n_groups = wf.shape[1] // group_size
    wg = wf.reshape(rows, n_groups, group_size)
    qmax = float((1 << bits) - 1)
    if pad > 0:
        valid = torch.arange(n_groups * group_size, device=w.device) < cols
        vm = valid.reshape(1, n_groups, group_size)
        w_min = wg.masked_fill(~vm, float("inf")).amin(dim=-1, keepdim=True)
        w_max = wg.masked_fill(~vm, float("-inf")).amax(dim=-1, keepdim=True)
    else:
        w_min = wg.amin(dim=-1, keepdim=True)
        w_max = wg.amax(dim=-1, keepdim=True)
    scale = ((w_max - w_min) / qmax).clamp_min(1e-8).to(torch.float16).float().clamp_min(1e-7)
    zp = torch.round(-w_min / scale).clamp(0.0, qmax)
    q = torch.round(wg / scale + zp).clamp(0.0, qmax)
    dq = (q - zp) * scale
    return dq.reshape(rows, -1)[:, :cols].to(orig_dtype)


def rtn_quant_dequant_2d_mseclip(
    w: torch.Tensor,
    bits: int = 4,
    group_size: int = 128,
    ratios: tuple[float, ...] = (1.0, 0.95, 0.90, 0.85, 0.80),
) -> torch.Tensor:
    """Zero-overhead group-wise MSE-optimal clipped asymmetric quantization (exact tail masking)."""
    orig_dtype = w.dtype
    wf = w.detach().float()
    rows, cols = wf.shape
    pad = (group_size - (cols % group_size)) % group_size
    if pad > 0:
        wf = F.pad(wf, (0, pad))
    n_groups = wf.shape[1] // group_size
    wg = wf.reshape(rows, n_groups, group_size)
    qmax = float((1 << bits) - 1)
    if pad > 0:
        valid = torch.arange(n_groups * group_size, device=w.device) < cols
        vm = valid.reshape(1, n_groups, group_size)
        vf = vm.float()
        w_min_raw = wg.masked_fill(~vm, float("inf")).amin(dim=-1, keepdim=True)
        w_max_raw = wg.masked_fill(~vm, float("-inf")).amax(dim=-1, keepdim=True)
    else:
        vf = None
        w_min_raw = wg.amin(dim=-1, keepdim=True)
        w_max_raw = wg.amax(dim=-1, keepdim=True)
    mid = 0.5 * (w_min_raw + w_max_raw)
    half = 0.5 * (w_max_raw - w_min_raw)

    best_dq = None
    best_err = None
    for alpha in ratios:
        lo = mid - alpha * half
        hi = mid + alpha * half
        scale = ((hi - lo) / qmax).clamp_min(1e-8).to(torch.float16).float().clamp_min(1e-7)
        zp = torch.round(-lo / scale).clamp(0.0, qmax)
        q = torch.round(wg / scale + zp).clamp(0.0, qmax)
        dq = (q - zp) * scale
        sq = (wg - dq) ** 2
        err = (sq * vf).sum(dim=-1, keepdim=True) if vf is not None else sq.sum(dim=-1, keepdim=True)
        if best_dq is None:
            best_dq = dq
            best_err = err
        else:
            better = err < best_err
            best_dq = torch.where(better, dq, best_dq)
            best_err = torch.where(better, err, best_err)

    require(best_dq is not None, "MSE clip search produced None")
    return best_dq.reshape(rows, -1)[:, :cols].to(orig_dtype)


def build_pcwsc_chol(hessian: torch.Tensor, a_rel: float = 0.15) -> tuple[torch.Tensor | None, float]:
    """Compute upper-triangular Cholesky factor of (H + a*I)^{-1} with progressive damping."""
    cols = int(hessian.shape[0])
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


def build_tikhonov_factor(
    hessian: torch.Tensor,
    beta: float = 0.10,
) -> tuple[torch.Tensor | None, torch.Tensor | None]:
    """Return trace-normalized H_norm (mean diag = 1) and Cholesky factor L_c of (1-beta)H_norm + beta*I."""
    cols = int(hessian.shape[0])
    device = hessian.device
    h = 0.5 * (hessian.float() + hessian.float().t())
    mean_diag = float(torch.diag(h).mean().item())
    if not math.isfinite(mean_diag) or mean_diag <= 1e-12:
        return None, None
    h_norm = h / mean_diag
    c_mat = (1.0 - beta) * h_norm
    idx = torch.arange(cols, device=device)
    c_mat[idx, idx] += beta
    for extra in (0.0, 1e-4, 1e-2):
        try:
            cm = c_mat.clone()
            if extra > 0.0:
                cm[idx, idx] += extra
            l_c = torch.linalg.cholesky(cm)
            return h_norm, l_c
        except RuntimeError:
            continue
    return None, None


def pcwsc_asymmetric_from_chol(
    w: torch.Tensor,
    chol: torch.Tensor,
    bits: int = 4,
    group_size: int = 128,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Exact asymmetric PC-WSC returning (Q_orig_dtype, scales_f32, zeros_f32).

    Handles arbitrary cols (including 704, 2112, 4304) with exact tail-group boundaries.
    """
    orig_dtype = w.dtype
    wf = w.detach().float().clone()
    rows, cols = wf.shape
    block_size = group_size
    n_groups = (cols + group_size - 1) // group_size
    qmax = float((1 << bits) - 1)
    q_out = torch.empty_like(wf)
    scales = torch.empty((rows, n_groups), dtype=torch.float32, device=w.device)
    zeros = torch.empty((rows, n_groups), dtype=torch.float32, device=w.device)

    for g_idx, i1 in enumerate(range(0, cols, block_size)):
        i2 = min(i1 + block_size, cols)
        cnt = i2 - i1
        w_blk = wf[:, i1:i2].clone()
        q_blk = torch.empty_like(w_blk)
        err_blk = torch.empty_like(w_blk)
        hinv_blk = chol[i1:i2, i1:i2]
        hinv_diag_list = torch.diagonal(hinv_blk).detach().cpu().tolist()

        w_min = w_blk.amin(dim=-1)
        w_max = w_blk.amax(dim=-1)
        sc = ((w_max - w_min) / qmax).clamp_min(1e-8).to(torch.float16).float().clamp_min(1e-7)
        zp = torch.round(-w_min / sc).clamp(0.0, qmax)
        scales[:, g_idx] = sc
        zeros[:, g_idx] = zp

        for j in range(cnt):
            wj = w_blk[:, j]
            qj = (torch.round(wj / sc + zp).clamp(0.0, qmax) - zp) * sc
            q_blk[:, j] = qj
            d = float(hinv_diag_list[j])
            if abs(d) < 1e-8:
                d = 1e-8 if d >= 0.0 else -1e-8
            err = (wj - qj) / d
            err_blk[:, j] = err
            if j + 1 < cnt:
                w_blk[:, j + 1 :] -= err.unsqueeze(1) * hinv_blk[j, j + 1 :].unsqueeze(0)

        q_out[:, i1:i2] = q_blk
        if i2 < cols:
            wf[:, i2:] -= torch.matmul(err_blk, chol[i1:i2, i2:])

    return q_out.to(orig_dtype), scales, zeros


def worst_direction_rayleigh(
    delta: torch.Tensor,
    l_c: torch.Tensor,
    n_iter: int = 14,
) -> tuple[float, torch.Tensor]:
    """Power iteration for lambda_max(C^{-1/2} Delta^T Delta C^{-1/2}) and u with u^T C u = 1."""
    cols = int(l_c.shape[0])
    z = torch.ones((cols, 1), dtype=delta.dtype, device=delta.device)
    z = z / z.norm().clamp_min(1e-12)
    l_ct = l_c.t()
    for _ in range(n_iter):
        u = torch.linalg.solve_triangular(l_ct, z, upper=True)
        p = torch.matmul(delta, u)
        p = p / p.norm().clamp_min(1e-12)
        rhs = torch.matmul(delta.t(), p)
        z = torch.linalg.solve_triangular(l_c, rhs, upper=False)
        z = z / z.norm().clamp_min(1e-12)
    u = torch.linalg.solve_triangular(l_ct, z, upper=True).squeeze(1)
    du = torch.matmul(delta, u)
    lam = float(torch.dot(du, du).item())
    return lam, u


def worst_direction_rayleigh_batched(
    delta: torch.Tensor,
    l_c: torch.Tensor,
    n_iter: int = 14,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Exact batched power iteration across B matrices sharing L_c: delta (B, R, C) -> (lam (B,), u (B, C))."""
    bsz, _, cols = delta.shape
    z = torch.ones((cols, bsz), dtype=delta.dtype, device=delta.device)
    z = z / z.norm(dim=0, keepdim=True).clamp_min(1e-12)
    l_ct = l_c.t()
    for _ in range(n_iter):
        u_cb = torch.linalg.solve_triangular(l_ct, z, upper=True)  # (C, B)
        u_bc1 = u_cb.t().unsqueeze(-1)  # (B, C, 1)
        p = torch.bmm(delta, u_bc1)  # (B, R, 1)
        p = p / p.norm(dim=1, keepdim=True).clamp_min(1e-12)
        rhs = torch.bmm(delta.transpose(1, 2), p).squeeze(-1).t()  # (C, B)
        z = torch.linalg.solve_triangular(l_c, rhs, upper=False)  # (C, B)
        z = z / z.norm(dim=0, keepdim=True).clamp_min(1e-12)
    u_cb = torch.linalg.solve_triangular(l_ct, z, upper=True)  # (C, B)
    u_bc = u_cb.t().contiguous()  # (B, C)
    du = torch.bmm(delta, u_bc.unsqueeze(-1)).squeeze(-1)  # (B, R)
    lam = (du * du).sum(dim=1)  # (B,)
    return lam, u_bc


def drq_refine_asymmetric(
    w: torch.Tensor,
    q_init: torch.Tensor,
    scales: torch.Tensor,
    zeros: torch.Tensor,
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
    """Exact DRQ Algorithm 1 / Appendix C (arXiv:2610.11226) on fixed asymmetric integer grid."""
    orig_dtype = w.dtype
    wf = w.detach().float()
    q_cur = q_init.detach().float().clone()
    rows, cols = wf.shape
    qmax = float((1 << bits) - 1)
    sc_full = scales.repeat_interleave(group_size, dim=1)[:, :cols]
    zp_full = zeros.repeat_interleave(group_size, dim=1)[:, :cols]
    h_diag = torch.diag(h_norm)

    d0 = q_cur - wf
    dh_cur = torch.matmul(d0, h_norm)
    l0 = float(torch.sum(dh_cur * d0).item())
    lam0, u_cur = worst_direction_rayleigh(d0, l_c, n_iter=power_iters)
    obj0 = l0 + alpha * lam0

    l_cur, lam_cur, obj_cur = l0, lam0, obj0
    accepted_rounds = 0
    total_rows_updated = 0

    for _round in range(max_rounds):
        d_cur = q_cur - wf
        if _round > 0:
            dh_cur = torch.matmul(d_cur, h_norm)
        du = torch.matmul(d_cur, u_cur)
        grad = dh_cur + alpha * torch.outer(du, u_cur)
        a_col = h_diag + alpha * (u_cur * u_cur)

        q_int = torch.round(q_cur / sc_full + zp_full)
        valid_p = (q_int + 1.0) <= (qmax + 1e-4)
        valid_m = (q_int - 1.0) >= -1e-4
        sc_sq = sc_full * sc_full
        a_sc_sq = a_col.unsqueeze(0) * sc_sq
        two_g_sc = 2.0 * grad * sc_full

        dj_p = torch.where(valid_p, two_g_sc + a_sc_sq, torch.full_like(two_g_sc, 1e30))
        dj_m = torch.where(valid_m, -two_g_sc + a_sc_sq, torch.full_like(two_g_sc, 1e30))

        take_p = dj_p <= dj_m
        dj_best = torch.where(take_p, dj_p, dj_m)
        step_best = torch.where(take_p, sc_full, -sc_full)

        k_eff = min(top_k_per_row, cols)
        top_vals, top_cols = torch.topk(-dj_best, k=k_eff, dim=1)
        top_dj = -top_vals
        top_step = torch.gather(step_best, 1, top_cols)

        best_dec = -top_dj[:, 0]
        best_c1 = top_cols[:, 0].clone()
        best_s1 = top_step[:, 0].clone()
        best_is_pair = torch.zeros(rows, dtype=torch.bool, device=wf.device)
        best_c2 = torch.zeros(rows, dtype=torch.long, device=wf.device)
        best_s2 = torch.zeros(rows, dtype=wf.dtype, device=wf.device)

        u_top = u_cur[top_cols]
        for a_idx in range(k_eff):
            ca = top_cols[:, a_idx]
            sa = top_step[:, a_idx]
            dja = top_dj[:, a_idx]
            ua = u_top[:, a_idx]
            for b_idx in range(a_idx + 1, k_eff):
                cb = top_cols[:, b_idx]
                sb = top_step[:, b_idx]
                djb = top_dj[:, b_idx]
                ub = u_top[:, b_idx]
                cross = h_norm[ca, cb] + alpha * ua * ub
                pair_dec = -(dja + djb + 2.0 * cross * sa * sb)
                better = pair_dec > best_dec
                best_dec = torch.where(better, pair_dec, best_dec)
                best_c1 = torch.where(better, ca, best_c1)
                best_s1 = torch.where(better, sa, best_s1)
                best_c2 = torch.where(better, cb, best_c2)
                best_s2 = torch.where(better, sb, best_s2)
                best_is_pair = best_is_pair | better

        pos_rows = torch.nonzero(best_dec > 0.0, as_tuple=False).squeeze(1)
        if pos_rows.numel() == 0:
            break
        order = torch.argsort(best_dec[pos_rows], descending=True)
        ranked_rows = pos_rows[order]

        c1 = best_c1[ranked_rows]
        s1 = best_s1[ranked_rows]
        is_pair = best_is_pair[ranked_rows]
        c2 = best_c2[ranked_rows]
        s2 = best_s2[ranked_rows]

        dl_cal = 2.0 * dh_cur[ranked_rows, c1] * s1 + h_diag[c1] * (s1 * s1)
        if bool(is_pair.any().item()):
            dl_extra = (
                2.0 * dh_cur[ranked_rows, c2] * s2
                + h_diag[c2] * (s2 * s2)
                + 2.0 * h_norm[c1, c2] * s1 * s2
            )
            dl_cal = torch.where(is_pair, dl_cal + dl_extra, dl_cal)
        cum_dl_cal = torch.cumsum(dl_cal.double(), dim=0)

        n_pos = int(ranked_rows.numel())
        best_cand = None
        best_cand_obj = obj_cur
        best_cand_l = l_cur
        best_cand_lam = lam_cur
        best_cand_u = u_cur
        best_cnt = 0

        tested: set[int] = set()
        for frac in (1.0 / 32.0, 1.0 / 16.0, 1.0 / 8.0, 1.0 / 4.0, 1.0 / 2.0, 1.0):
            cnt = max(1, int(round(frac * n_pos)))
            if cnt in tested:
                continue
            tested.add(cnt)
            l_cand = l_cur + float(cum_dl_cal[cnt - 1].item())
            if l_cand > l0 * (1.0 + max_cal_inc):
                continue
            sel = ranked_rows[:cnt]
            q_try = q_cur.clone()
            q_try[sel, best_c1[sel]] += best_s1[sel]
            pair_sel = sel[best_is_pair[sel]]
            if pair_sel.numel() > 0:
                q_try[pair_sel, best_c2[pair_sel]] += best_s2[pair_sel]
            lam_t, u_t = worst_direction_rayleigh(q_try - wf, l_c, n_iter=power_iters)
            obj_t = l_cand + alpha * lam_t
            if obj_t < best_cand_obj:
                best_cand_obj = obj_t
                best_cand = q_try
                best_cand_l = l_cand
                best_cand_lam = lam_t
                best_cand_u = u_t
                best_cnt = cnt

        if best_cand is None:
            break
        q_cur = best_cand
        l_cur = best_cand_l
        lam_cur = best_cand_lam
        obj_cur = best_cand_obj
        u_cur = best_cand_u
        accepted_rounds += 1
        total_rows_updated += best_cnt

    stats = {
        "l0": l0,
        "l_final": l_cur,
        "lam0": lam0,
        "lam_final": lam_cur,
        "lam_reduction_pct": (1.0 - lam_cur / max(lam0, 1e-12)) * 100.0,
        "cal_mse_delta_pct": ((l_cur / max(l0, 1e-12)) - 1.0) * 100.0,
        "accepted_rounds": accepted_rounds,
        "total_rows_updated": total_rows_updated,
    }
    return q_cur.to(orig_dtype), stats


def drq_refine_asymmetric_batched(
    w_batch: torch.Tensor,
    q_init_batch: torch.Tensor,
    scales_batch: torch.Tensor,
    zeros_batch: torch.Tensor,
    h_norm: torch.Tensor,
    l_c: torch.Tensor,
    bits: int = 4,
    group_size: int = 128,
    alpha: float = 0.30,
    max_rounds: int = 3,
    max_cal_inc: float = 0.03,
    top_k_per_row: int = 8,
    power_iters: int = 14,
) -> tuple[torch.Tensor, list[dict[str, Any]]]:
    """Exact batched DRQ over B expert matrices sharing (h_norm, l_c); independent per-expert accept."""
    orig_dtype = w_batch.dtype
    wf = w_batch.detach().float()
    q_cur = q_init_batch.detach().float().clone()
    bsz, rows, cols = wf.shape
    dev = wf.device
    qmax = float((1 << bits) - 1)
    sc_full = scales_batch.repeat_interleave(group_size, dim=2)[:, :, :cols]
    zp_full = zeros_batch.repeat_interleave(group_size, dim=2)[:, :, :cols]
    h_diag = torch.diag(h_norm)
    fracs = (1.0 / 32.0, 1.0 / 16.0, 1.0 / 8.0, 1.0 / 4.0, 1.0 / 2.0, 1.0)

    d0 = q_cur - wf
    dh_cur = torch.matmul(d0, h_norm)
    l0 = (dh_cur * d0).sum(dim=(1, 2)).cpu().tolist()
    lam0_t, u_cur = worst_direction_rayleigh_batched(d0, l_c, n_iter=power_iters)
    lam0 = lam0_t.cpu().tolist()

    l_cur = list(l0)
    lam_cur = list(lam0)
    obj_cur = [l0[b] + alpha * lam0[b] for b in range(bsz)]
    acc_rounds = [0] * bsz
    tot_rows = [0] * bsz
    active = [True] * bsz

    for _round in range(max_rounds):
        if not any(active):
            break
        d_cur = q_cur - wf
        if _round > 0:
            dh_cur = torch.matmul(d_cur, h_norm)
        du = torch.bmm(d_cur, u_cur.unsqueeze(-1)).squeeze(-1)  # (B, R)
        grad = dh_cur + alpha * (du.unsqueeze(2) * u_cur.unsqueeze(1))  # (B, R, C)
        a_col = h_diag.unsqueeze(0) + alpha * (u_cur * u_cur)  # (B, C)

        q_int = torch.round(q_cur / sc_full + zp_full)
        valid_p = (q_int + 1.0) <= (qmax + 1e-4)
        valid_m = (q_int - 1.0) >= -1e-4
        sc_sq = sc_full * sc_full
        a_sc_sq = a_col.unsqueeze(1) * sc_sq
        two_g_sc = 2.0 * grad * sc_full

        dj_p = torch.where(valid_p, two_g_sc + a_sc_sq, torch.full_like(two_g_sc, 1e30))
        dj_m = torch.where(valid_m, -two_g_sc + a_sc_sq, torch.full_like(two_g_sc, 1e30))
        take_p = dj_p <= dj_m
        dj_best = torch.where(take_p, dj_p, dj_m)
        step_best = torch.where(take_p, sc_full, -sc_full)

        k_eff = min(top_k_per_row, cols)
        top_vals, top_cols = torch.topk(-dj_best, k=k_eff, dim=2)  # (B, R, K)
        top_dj = -top_vals
        top_step = torch.gather(step_best, 2, top_cols)

        best_dec = -top_dj[:, :, 0]
        best_c1 = top_cols[:, :, 0].clone()
        best_s1 = top_step[:, :, 0].clone()
        best_is_pair = torch.zeros((bsz, rows), dtype=torch.bool, device=dev)
        best_c2 = torch.zeros((bsz, rows), dtype=torch.long, device=dev)
        best_s2 = torch.zeros((bsz, rows), dtype=wf.dtype, device=dev)

        # Gather u_cur[b, top_cols[b, r, k]] -> (B, R, K)
        u_top = torch.gather(
            u_cur.unsqueeze(1).expand(bsz, rows, cols),
            2,
            top_cols,
        )
        for a_idx in range(k_eff):
            ca = top_cols[:, :, a_idx]
            sa = top_step[:, :, a_idx]
            dja = top_dj[:, :, a_idx]
            ua = u_top[:, :, a_idx]
            for b_idx in range(a_idx + 1, k_eff):
                cb = top_cols[:, :, b_idx]
                sb = top_step[:, :, b_idx]
                djb = top_dj[:, :, b_idx]
                ub = u_top[:, :, b_idx]
                cross = h_norm[ca, cb] + alpha * ua * ub
                pair_dec = -(dja + djb + 2.0 * cross * sa * sb)
                better = pair_dec > best_dec
                best_dec = torch.where(better, pair_dec, best_dec)
                best_c1 = torch.where(better, ca, best_c1)
                best_s1 = torch.where(better, sa, best_s1)
                best_c2 = torch.where(better, cb, best_c2)
                best_s2 = torch.where(better, sb, best_s2)
                best_is_pair = best_is_pair | better

        # Per-expert ranking and cumulative calibration MSE delta
        ranked_per_b: list[torch.Tensor] = []
        cum_dl_per_b: list[torch.Tensor] = []
        for b in range(bsz):
            if not active[b]:
                ranked_per_b.append(torch.empty(0, dtype=torch.long, device=dev))
                cum_dl_per_b.append(torch.empty(0, dtype=torch.float64, device=dev))
                continue
            pos = torch.nonzero(best_dec[b] > 0.0, as_tuple=False).squeeze(1)
            if pos.numel() == 0:
                active[b] = False
                ranked_per_b.append(pos)
                cum_dl_per_b.append(torch.empty(0, dtype=torch.float64, device=dev))
                continue
            order = torch.argsort(best_dec[b, pos], descending=True)
            rr = pos[order]
            c1_b = best_c1[b, rr]
            s1_b = best_s1[b, rr]
            ip_b = best_is_pair[b, rr]
            c2_b = best_c2[b, rr]
            s2_b = best_s2[b, rr]
            dl = 2.0 * dh_cur[b, rr, c1_b] * s1_b + h_diag[c1_b] * (s1_b * s1_b)
            if bool(ip_b.any().item()):
                dl_ex = (
                    2.0 * dh_cur[b, rr, c2_b] * s2_b
                    + h_diag[c2_b] * (s2_b * s2_b)
                    + 2.0 * h_norm[c1_b, c2_b] * s1_b * s2_b
                )
                dl = torch.where(ip_b, dl + dl_ex, dl)
            ranked_per_b.append(rr)
            cum_dl_per_b.append(torch.cumsum(dl.double(), dim=0))

        # Batched line search across fractions
        best_cand_q: list[torch.Tensor | None] = [None] * bsz
        best_cand_obj = list(obj_cur)
        best_cand_l = list(l_cur)
        best_cand_lam = list(lam_cur)
        best_cand_u = u_cur.clone()
        best_cnt = [0] * bsz
        tested_per_b: list[set[int]] = [set() for _ in range(bsz)]

        for frac in fracs:
            q_try_batch = q_cur.clone()
            cand_indices: list[int] = []
            cand_l_vals: list[float] = []
            cand_cnts: list[int] = []
            for b in range(bsz):
                if not active[b]:
                    continue
                n_pos = int(ranked_per_b[b].numel())
                cnt = max(1, int(round(frac * n_pos)))
                if cnt in tested_per_b[b]:
                    continue
                tested_per_b[b].add(cnt)
                l_cand = l_cur[b] + float(cum_dl_per_b[b][cnt - 1].item())
                if l_cand > l0[b] * (1.0 + max_cal_inc):
                    continue
                sel = ranked_per_b[b][:cnt]
                q_try_batch[b, sel, best_c1[b, sel]] += best_s1[b, sel]
                p_sel = sel[best_is_pair[b, sel]]
                if p_sel.numel() > 0:
                    q_try_batch[b, p_sel, best_c2[b, p_sel]] += best_s2[b, p_sel]
                cand_indices.append(b)
                cand_l_vals.append(l_cand)
                cand_cnts.append(cnt)

            if not cand_indices:
                continue
            idx_t = torch.tensor(cand_indices, dtype=torch.long, device=dev)
            lam_t, u_t = worst_direction_rayleigh_batched(
                q_try_batch[idx_t] - wf[idx_t], l_c, n_iter=power_iters
            )
            lam_list = lam_t.cpu().tolist()
            for loc_i, b in enumerate(cand_indices):
                l_cand = cand_l_vals[loc_i]
                lam_v = float(lam_list[loc_i])
                obj_v = l_cand + alpha * lam_v
                if obj_v < best_cand_obj[b]:
                    best_cand_obj[b] = obj_v
                    best_cand_q[b] = q_try_batch[b].clone()
                    best_cand_l[b] = l_cand
                    best_cand_lam[b] = lam_v
                    best_cand_u[b] = u_t[loc_i]
                    best_cnt[b] = cand_cnts[loc_i]

        for b in range(bsz):
            if not active[b]:
                continue
            if best_cand_q[b] is None:
                active[b] = False
            else:
                q_cur[b] = best_cand_q[b]
                l_cur[b] = best_cand_l[b]
                lam_cur[b] = best_cand_lam[b]
                obj_cur[b] = best_cand_obj[b]
                u_cur[b] = best_cand_u[b]
                acc_rounds[b] += 1
                tot_rows[b] += best_cnt[b]

    stats_list: list[dict[str, Any]] = []
    for b in range(bsz):
        stats_list.append({
            "l0": l0[b],
            "l_final": l_cur[b],
            "lam0": lam0[b],
            "lam_final": lam_cur[b],
            "lam_reduction_pct": (1.0 - lam_cur[b] / max(lam0[b], 1e-12)) * 100.0,
            "cal_mse_delta_pct": ((l_cur[b] / max(l0[b], 1e-12)) - 1.0) * 100.0,
            "accepted_rounds": acc_rounds[b],
            "total_rows_updated": tot_rows[b],
        })
    return q_cur.to(orig_dtype), stats_list


# ---------------------------------------------------------------------------
# Contractive Zero-Expert-Edit V_ctrl Adapter (Gemma-4 embed_vision + router.proj)
# ---------------------------------------------------------------------------


class BoundedVisualRouterControlAdapter(nn.Module):
    """Lipschitz-bounded, norm-preserving zero-expert-edit V_ctrl adapter for Gemma-4.

    Hooks:
      - Vision-to-language projector output: model.model.embed_vision ([N_soft, 2816]).
      - Router pre-softmax linear outputs: model.model.language_model.layers[l].router.proj.
    Algebraic guarantees:
      1. Text-only turns never invoke embed_vision -> current_g_vis is None -> WT2_KLD = 0.0.
      2. ||h_out||_F <= (1 + eps) * ||h||_F ALWAYS (eps = 0.15 -> max_adv_frob_ratio <= 1.15).
      3. Zero base model or MoE expert parameters are ever modified.
    """

    def __init__(
        self,
        hidden_dim: int = 2816,
        num_layers: int = 30,
        num_experts: int = 128,
        low_rank: int = 16,
        svd_k: int = 8,
        eps: float = 0.15,
        router_bias_cap: float = 0.50,
        tau_lo: float = 30.0,
        tau_hi: float = 48.0,
        init_tau: float = 39.0,
        init_alpha: float = 0.65,
    ) -> None:
        super().__init__()
        self.hidden_dim = hidden_dim
        self.num_layers = num_layers
        self.num_experts = num_experts
        self.svd_k = svd_k
        self.eps = float(eps)
        self.router_bias_cap = float(router_bias_cap)
        self.tau_lo = float(tau_lo)
        self.tau_hi = float(max(tau_hi, tau_lo + 2.0))

        self.log_alpha = nn.Parameter(torch.tensor(math.log(init_alpha), dtype=torch.float32))
        self.tau_raw = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))
        frac = min(max((init_tau - self.tau_lo) / (self.tau_hi - self.tau_lo), 0.05), 0.95)
        with torch.no_grad():
            self.tau_raw.fill_(math.log(frac / (1.0 - frac)))

        self.w_contract_logit = nn.Parameter(torch.tensor(2.2, dtype=torch.float32))
        self.w_mean_logit = nn.Parameter(torch.tensor(0.0, dtype=torch.float32))

        self.merger_a = nn.Parameter(torch.randn(hidden_dim, low_rank, dtype=torch.float32) * 0.02)
        self.merger_b = nn.Parameter(torch.randn(hidden_dim, low_rank, dtype=torch.float32) * 0.02)
        self.res_scale_logit = nn.Parameter(torch.tensor(-3.0, dtype=torch.float32))

        self.router_scale = nn.Parameter(torch.zeros(num_layers, num_experts, dtype=torch.float32))
        self.router_bias = nn.Parameter(torch.zeros(num_layers, num_experts, dtype=torch.float32))

        self.current_g_vis: torch.Tensor | None = None
        self.current_erank_before: torch.Tensor | None = None
        self.current_erank_after: torch.Tensor | None = None
        self.current_rel_delta_frob: torch.Tensor | None = None
        self.current_frob_ratio: torch.Tensor | None = None

    def get_tau(self) -> torch.Tensor:
        return self.tau_lo + (self.tau_hi - self.tau_lo) * torch.sigmoid(self.tau_raw)

    def get_alpha(self) -> torch.Tensor:
        return torch.exp(self.log_alpha).clamp(0.4, 4.0)

    def reset_state(self) -> None:
        self.current_g_vis = None
        self.current_erank_before = None
        self.current_erank_after = None
        self.current_rel_delta_frob = None
        self.current_frob_ratio = None

    def param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters())

    def transform_projector(self, out: torch.Tensor) -> torch.Tensor:
        orig_shape = out.shape
        orig_dtype = out.dtype
        h = out.reshape(-1, orig_shape[-1]).float()
        h_norm = torch.linalg.norm(h).clamp_min(1e-6)

        er_before = SafeErankFn.apply(h)
        alpha = self.get_alpha()
        tau = self.get_tau()
        g_vis = torch.sigmoid(alpha * (er_before - tau))

        a_norm = self.merger_a / torch.sqrt((self.merger_a * self.merger_a).sum(dim=0, keepdim=True) + 1e-8)
        b_norm = self.merger_b / torch.sqrt((self.merger_b * self.merger_b).sum(dim=0, keepdim=True) + 1e-8)
        res_gain = self.eps * torch.sigmoid(self.res_scale_logit)

        h_svd = SafeTopKSVD.apply(h, self.svd_k, 1e-5)
        h_mean = h.mean(dim=0, keepdim=True).expand_as(h)
        w_mean = torch.sigmoid(self.w_mean_logit)
        w_contract = torch.sigmoid(self.w_contract_logit)
        h_safe = (1.0 - w_mean) * h_svd + w_mean * h_mean
        h_base = (1.0 - g_vis * w_contract) * h + (g_vis * w_contract) * h_safe

        raw_res = torch.tanh((h_base @ a_norm) @ b_norm.t())
        res_norm = torch.sqrt((raw_res * raw_res).sum() + 1e-8)
        res_cap = torch.clamp((self.eps * h_norm) / res_norm, max=1.0)
        h_cand = h_base + g_vis * (res_gain / max(self.eps, 1e-6)) * raw_res * res_cap

        cand_norm = torch.sqrt((h_cand * h_cand).sum() + 1e-8)
        ceil_scale = torch.clamp(((1.0 + self.eps) * h_norm) / cand_norm, max=1.0)
        h_ctrl = h_cand * ceil_scale

        er_after = SafeErankFn.apply(h_ctrl)
        rel_delta = torch.linalg.norm(h_ctrl - h) / h_norm
        frob_ratio = torch.linalg.norm(h_ctrl) / h_norm

        self.current_g_vis = g_vis
        self.current_erank_before = er_before
        self.current_erank_after = er_after
        self.current_rel_delta_frob = rel_delta
        self.current_frob_ratio = frob_ratio
        return h_ctrl.reshape(orig_shape).to(orig_dtype)

    def transform_router_proj(self, layer_idx: int, router_logits: torch.Tensor) -> torch.Tensor:
        if self.current_g_vis is None:
            return router_logits
        g_vis = self.current_g_vis.to(device=router_logits.device, dtype=torch.float32)
        s_l = 0.25 * torch.tanh(self.router_scale[layer_idx]).to(
            device=router_logits.device, dtype=torch.float32
        )
        b_l = self.router_bias_cap * torch.tanh(self.router_bias[layer_idx]).to(
            device=router_logits.device, dtype=torch.float32
        )
        adj = router_logits.float() * (1.0 + g_vis * s_l) + g_vis * b_l
        return adj.to(router_logits.dtype)


# ---------------------------------------------------------------------------
# Gemma-4 Architecture Introspection, Telemetry Hooks & Evaluation Helpers
# ---------------------------------------------------------------------------


def apply_gemma4_softcap(logits: torch.Tensor, model: nn.Module) -> torch.Tensor:
    cap = getattr(model.config.get_text_config(), "final_logit_softcapping", None)
    if cap is not None:
        c = float(cap)
        return torch.tanh(logits / c) * c
    return logits


def sha256_all_moe_experts(model: nn.Module) -> tuple[str, int, int]:
    """Exact bit-level SHA-256 over all 30x128=3,840 Gemma-4 MoE expert tensors."""
    h = hashlib.sha256()
    n_layers = 0
    n_experts = 0
    for l_idx, layer in enumerate(model.model.language_model.layers):
        exp = getattr(layer, "experts", None)
        if exp is None:
            continue
        n_layers += 1
        n_experts += int(exp.gate_up_proj.shape[0])
        for pname in ("gate_up_proj", "down_proj"):
            t = getattr(exp, pname).detach().to("cpu").contiguous()
            h.update(f"L{l_idx}:{pname}:{tuple(t.shape)}:{t.dtype}".encode("utf-8"))
            h.update(memoryview(t.view(torch.uint8).numpy()))
    return h.hexdigest(), n_layers, n_experts


def sha256_named_linears(model: nn.Module, linear_names: list[str]) -> str:
    name_to_mod = dict(model.named_modules())
    h = hashlib.sha256()
    for m_name in sorted(linear_names):
        w = name_to_mod[m_name].weight.detach().to("cpu").contiguous()
        h.update(f"{m_name}:{tuple(w.shape)}:{w.dtype}".encode("utf-8"))
        h.update(memoryview(w.view(torch.uint8).numpy()))
    return h.hexdigest()


def discover_gemma4_modules(model: nn.Module) -> dict[str, Any]:
    """Discover exact module names for experts, routers, text attn, vision linears, and dense MLP."""
    text_layers = model.model.language_model.layers
    layer_types = list(model.config.get_text_config().layer_types)
    require(len(layer_types) == len(text_layers),
            f"layer_types len {len(layer_types)} != {len(text_layers)}")

    expert_layer_indices: list[int] = []
    router_proj_names: list[str] = []
    text_attn_linear_names: list[str] = []
    text_attn_sliding_names: list[str] = []
    text_attn_full_names: list[str] = []
    dense_mlp_linear_names: list[str] = []
    vision_linear_names: list[str] = []

    for l_idx, layer in enumerate(text_layers):
        if getattr(layer, "experts", None) is not None:
            expert_layer_indices.append(l_idx)
        if getattr(layer, "router", None) is not None and isinstance(layer.router.proj, nn.Linear):
            router_proj_names.append(f"model.language_model.layers.{l_idx}.router.proj")
        ltype = layer_types[l_idx]
        for proj_name in ("q_proj", "k_proj", "v_proj", "o_proj"):
            mod = getattr(layer.self_attn, proj_name, None)
            if isinstance(mod, nn.Linear):
                full_name = f"model.language_model.layers.{l_idx}.self_attn.{proj_name}"
                text_attn_linear_names.append(full_name)
                if ltype == "full_attention":
                    text_attn_full_names.append(full_name)
                else:
                    text_attn_sliding_names.append(full_name)
        for mlp_name in ("gate_proj", "up_proj", "down_proj"):
            mod = getattr(layer.mlp, mlp_name, None)
            if isinstance(mod, nn.Linear):
                dense_mlp_linear_names.append(f"model.language_model.layers.{l_idx}.mlp.{mlp_name}")

    for name, mod in model.named_modules():
        if not isinstance(mod, nn.Linear):
            continue
        if name.startswith("model.vision_tower.encoder.layers.") or name == "model.embed_vision.embedding_projection":
            vision_linear_names.append(name)

    return {
        "layer_types": layer_types,
        "expert_layer_indices": expert_layer_indices,
        "router_proj_names": router_proj_names,
        "text_attn_linear_names": text_attn_linear_names,
        "text_attn_sliding_names": text_attn_sliding_names,
        "text_attn_full_names": text_attn_full_names,
        "dense_mlp_linear_names": dense_mlp_linear_names,
        "vision_linear_names": vision_linear_names,
        "attn_vis_linear_names": text_attn_linear_names + vision_linear_names,
    }


def compute_exact_param_census(model: nn.Module, mod_info: dict[str, Any]) -> dict[str, Any]:
    """Exact parameter breakdown on GPU avoiding double-counting tied lm_head/embed_tokens."""
    name_to_mod = dict(model.named_modules())
    seen_ptrs: set[int] = set()
    total_unique = 0
    for _, p in model.named_parameters():
        ptr = int(p.data_ptr())
        if ptr not in seen_ptrs:
            seen_ptrs.add(ptr)
            total_unique += int(p.numel())

    experts_params = 0
    for l_idx in mod_info["expert_layer_indices"]:
        exp = model.model.language_model.layers[l_idx].experts
        experts_params += int(exp.gate_up_proj.numel() + exp.down_proj.numel())

    router_proj_params = sum(int(name_to_mod[n].weight.numel()) for n in mod_info["router_proj_names"])
    routers_total_params = 0
    for l_idx in mod_info["expert_layer_indices"]:
        rtr = model.model.language_model.layers[l_idx].router
        routers_total_params += sum(int(p.numel()) for p in rtr.parameters())

    text_attn_params = sum(int(name_to_mod[n].weight.numel()) for n in mod_info["text_attn_linear_names"])
    text_attn_sliding_params = sum(int(name_to_mod[n].weight.numel()) for n in mod_info["text_attn_sliding_names"])
    text_attn_full_params = sum(int(name_to_mod[n].weight.numel()) for n in mod_info["text_attn_full_names"])
    dense_mlp_params = sum(int(name_to_mod[n].weight.numel()) for n in mod_info["dense_mlp_linear_names"])
    vision_lin_params = sum(int(name_to_mod[n].weight.numel()) for n in mod_info["vision_linear_names"])
    embed_vision_params = int(model.model.embed_vision.embedding_projection.weight.numel())
    embed_tokens_params = int(model.model.language_model.embed_tokens.weight.numel())

    accounted = (
        experts_params
        + routers_total_params
        + text_attn_params
        + dense_mlp_params
        + vision_lin_params
        + embed_tokens_params
    )
    other_bf16_params = total_unique - accounted
    layer_types = mod_info["layer_types"]
    return {
        "total_gpu_params": total_unique,
        "experts_params": experts_params,
        "experts_pct_of_gpu": round(100.0 * experts_params / max(total_unique, 1), 4),
        "routers_params": routers_total_params,
        "router_proj_params": router_proj_params,
        "routers_pct_of_gpu": round(100.0 * routers_total_params / max(total_unique, 1), 4),
        "text_attn_params": text_attn_params,
        "text_attn_pct_of_gpu": round(100.0 * text_attn_params / max(total_unique, 1), 4),
        "text_attn_sliding_params": text_attn_sliding_params,
        "text_attn_full_params": text_attn_full_params,
        "dense_mlp_params": dense_mlp_params,
        "dense_mlp_pct_of_gpu": round(100.0 * dense_mlp_params / max(total_unique, 1), 4),
        "vision_lin_params": vision_lin_params,
        "embed_vision_params": embed_vision_params,
        "vision_lin_pct_of_gpu": round(100.0 * vision_lin_params / max(total_unique, 1), 4),
        "attn_plus_vis_params": text_attn_params + vision_lin_params,
        "attn_plus_vis_pct_of_gpu": round(100.0 * (text_attn_params + vision_lin_params) / max(total_unique, 1), 4),
        "embed_tokens_params": embed_tokens_params,
        "embed_tokens_pct_of_gpu": round(100.0 * embed_tokens_params / max(total_unique, 1), 4),
        "other_bf16_params": other_bf16_params,
        "n_text_layers": len(layer_types),
        "n_sliding_layers": sum(1 for t in layer_types if t == "sliding_attention"),
        "n_full_layers": sum(1 for t in layer_types if t == "full_attention"),
        "n_vision_layers": len(model.model.vision_tower.encoder.layers),
        "n_experts_per_layer": int(model.config.get_text_config().num_experts),
        "n_total_experts": len(mod_info["expert_layer_indices"]) * int(model.config.get_text_config().num_experts),
        "top_k_experts": int(model.config.get_text_config().top_k_experts),
        "n_attn_vis_linears": len(mod_info["attn_vis_linear_names"]),
    }


def compute_effective_bpw_and_gib(
    census: dict[str, Any],
    experts_bpw: float,
    attn_vis_bpw: float,
    routers_bpw: float = 16.0,
) -> dict[str, float]:
    tot = census["total_gpu_params"]
    exp_p = census["experts_params"]
    av_p = census["attn_plus_vis_params"]
    rtr_p = census["router_proj_params"]
    emb_p = census["embed_tokens_params"]
    rest_p = tot - exp_p - av_p - rtr_p
    total_bits = exp_p * experts_bpw + av_p * attn_vis_bpw + rtr_p * routers_bpw + rest_p * 16.0
    non_emb_bits = total_bits - emb_p * 16.0
    return {
        "experts_bpw": round(experts_bpw, 4),
        "attn_vis_bpw": round(attn_vis_bpw, 4),
        "routers_bpw": round(routers_bpw, 4),
        "effective_bpw_all_gpu": round(total_bits / max(tot, 1), 4),
        "effective_bpw_non_embed": round(non_emb_bits / max(tot - emb_p, 1), 4),
        "estimated_gpu_model_gib": round(total_bits / (8.0 * (1024.0 ** 3)), 3),
    }


def compute_vision_geometry(proj_out: torch.Tensor) -> dict[str, Any]:
    h = proj_out.detach().reshape(-1, proj_out.shape[-1]).float()
    frob = float(torch.linalg.norm(h).item())
    m, n = h.shape
    mat = h.t() if m > n else h
    gram = mat @ mat.t()
    gram = 0.5 * (gram + gram.t())
    evals = torch.linalg.eigvalsh(gram).clamp_min(1e-12)
    p = evals / evals.sum()
    erank = float(torch.exp(-(p * torch.log(p)).sum()).item())
    s_top1 = float(torch.sqrt(evals[-1]).item())
    return {
        "n_tokens": int(m),
        "dim": int(n),
        "frob_norm": round(frob, 4),
        "erank": round(erank, 4),
        "top1_sigma": round(s_top1, 4),
    }


@contextmanager
def capture_router_and_vision(model: nn.Module):
    """Capture Gemma-4 embed_vision geometry and last-token top-8 router selections across all 30 layers."""
    cap: dict[str, Any] = {
        "vision_geom": None,
        "router_top8_last": {},
    }
    handles = []

    def vis_hook(_mod: nn.Module, _inp: Any, out: torch.Tensor) -> None:
        cap["vision_geom"] = compute_vision_geometry(out)

    handles.append(model.model.embed_vision.register_forward_hook(vis_hook))
    for l_idx, layer in enumerate(model.model.language_model.layers):
        rtr = getattr(layer, "router", None)
        if rtr is None:
            continue

        def make_rhook(li: int):
            def rhook(_mod: nn.Module, _inp: Any, out: tuple[torch.Tensor, ...]) -> None:
                # Gemma4TextRouter returns (router_probabilities, top_k_weights, top_k_index)
                top_k_idx = out[2]
                cap["router_top8_last"][li] = top_k_idx[-1].detach().cpu().tolist()
            return rhook

        handles.append(rtr.register_forward_hook(make_rhook(l_idx)))

    try:
        yield cap
    finally:
        for h in handles:
            h.remove()


def compare_router_states(
    cur: dict[int, list[int]],
    ref: dict[int, list[int]],
    layer_types: list[str],
) -> dict[str, float]:
    all_jacc, all_repl = [], []
    slide_repl, full_repl = [], []
    for li, ref_ids in ref.items():
        cur_ids = cur.get(li)
        if cur_ids is None:
            continue
        s_ref = set(ref_ids)
        s_cur = set(cur_ids)
        inter = len(s_ref & s_cur)
        union = max(len(s_ref | s_cur), 1)
        jacc = inter / union
        repl = 1.0 - (inter / max(len(s_ref), 1))
        all_jacc.append(jacc)
        all_repl.append(repl)
        if li < len(layer_types) and layer_types[li] == "full_attention":
            full_repl.append(repl)
        else:
            slide_repl.append(repl)
    return {
        "mean_top8_jaccard": float(np.mean(all_jacc)) if all_jacc else 0.0,
        "mean_top8_replacement_rate": float(np.mean(all_repl)) if all_repl else 0.0,
        "sliding_mean_replacement_rate": float(np.mean(slide_repl)) if slide_repl else 0.0,
        "full_mean_replacement_rate": float(np.mean(full_repl)) if full_repl else 0.0,
    }


@contextmanager
def attach_vctrl_adapter(
    model: nn.Module,
    adapter: BoundedVisualRouterControlAdapter,
    tracker: dict[str, Any] | None = None,
):
    handles = []

    def proj_hook(_mod: nn.Module, _inp: Any, out: torch.Tensor) -> torch.Tensor:
        if tracker is not None:
            tracker["before"] = compute_vision_geometry(out)
        y = adapter.transform_projector(out)
        if tracker is not None:
            tracker["after"] = compute_vision_geometry(y)
            tracker["g_vis"] = float(adapter.current_g_vis.detach().item()) if adapter.current_g_vis is not None else 0.0
            tracker["rel_delta_frob"] = (
                float(adapter.current_rel_delta_frob.detach().item())
                if adapter.current_rel_delta_frob is not None
                else 0.0
            )
            tracker["frob_ratio"] = (
                float(adapter.current_frob_ratio.detach().item())
                if adapter.current_frob_ratio is not None
                else 1.0
            )
        return y

    handles.append(model.model.embed_vision.register_forward_hook(proj_hook))
    for l_idx, layer in enumerate(model.model.language_model.layers):
        rtr = getattr(layer, "router", None)
        if rtr is None:
            continue

        def make_rhook(li: int):
            def rhook(_mod: nn.Module, _inp: Any, out: torch.Tensor) -> torch.Tensor:
                return adapter.transform_router_proj(li, out)
            return rhook

        handles.append(rtr.proj.register_forward_hook(make_rhook(l_idx)))

    try:
        yield
    finally:
        for h in handles:
            h.remove()


def build_gemma4_image_inputs(
    processor: Any,
    rgb_u8: np.ndarray,
    question: str,
    device: torch.device,
) -> dict[str, torch.Tensor]:
    messages = [
        {
            "role": "user",
            "content": [
                {"type": "image"},
                {"type": "text", "text": question},
            ],
        }
    ]
    prompt = processor.apply_chat_template(
        messages,
        add_generation_prompt=True,
        tokenize=False,
        enable_thinking=False,
    )
    pil_img = rgb_u8_to_pil(rgb_u8)
    inputs = processor(text=[prompt], images=[pil_img], return_tensors="pt")
    out: dict[str, torch.Tensor] = {}
    for k, v in inputs.items():
        if isinstance(v, torch.Tensor):
            out[k] = v.to(device)
    return out


def kl_from_logprobs(logp_ref: torch.Tensor, logp_cur: torch.Tensor) -> float:
    p = torch.exp(logp_ref.float())
    kl = torch.sum(p * (logp_ref.float() - logp_cur.float())).clamp_min(0.0)
    return float(kl.item())


def score_ocr_exact(gen_text: str, expected: str) -> bool:
    clean = re.sub(r"<\|channel>thought.*?<channel\|>", "", gen_text, flags=re.DOTALL).strip()
    exp_u = expected.strip().upper()
    clean_u = clean.upper()
    if exp_u == clean_u:
        return True
    # Strict token/boundary match
    pat = r"(?<![A-Z0-9.])" + re.escape(exp_u) + r"(?![A-Z0-9.])"
    return re.search(pat, clean_u) is not None


def eval_wt2_full_vocab(
    model: nn.Module,
    eval_chunks: torch.Tensor,
    nvml_mon: NVMLPowerMonitor,
    device: torch.device,
    layer_types: list[str],
    ref_hidden: list[torch.Tensor] | None = None,
    ref_routers: list[dict[int, list[int]]] | None = None,
    capture_ref: bool = False,
    pre_call_hook: Any = None,
    max_chunks: int | None = None,
) -> tuple[dict[str, Any], list[torch.Tensor] | None, list[dict[int, list[int]]] | None]:
    """Exact full-vocab WT2 PPL, exact KLD vs BF16 (using cached hidden states), and top-8 router churn."""
    n_chunks = int(eval_chunks.shape[0]) if max_chunks is None else min(int(eval_chunks.shape[0]), int(max_chunks))
    total_nll = 0.0
    total_kld = 0.0
    total_pred = 0
    kld_per_chunk: list[float] = []
    captured_h: list[torch.Tensor] | None = [] if capture_ref else None
    captured_r: list[dict[int, list[int]]] | None = [] if capture_ref else None
    cur_routers: list[dict[int, list[int]]] = []

    with torch.no_grad():
        for idx in range(n_chunks):
            if pre_call_hook is not None:
                pre_call_hook()
            inp = eval_chunks[idx : idx + 1].to(device)
            nvml_mon.add_tokens(int(inp.shape[1]))
            with capture_router_and_vision(model) as cap:
                out = model.model(input_ids=inp, use_cache=False, return_dict=True)
            h_last = out.last_hidden_state  # (1, S, 2816)
            if capture_ref and captured_h is not None and captured_r is not None:
                captured_h.append(h_last.detach().to("cpu", dtype=torch.bfloat16))
                captured_r.append(cap["router_top8_last"])
            cur_routers.append(cap["router_top8_last"])

            logits_q = apply_gemma4_softcap(model.lm_head(h_last), model).float()
            shift_q = logits_q[:, :-1, :]
            targets = inp[:, 1:]
            logp_q = F.log_softmax(shift_q, dim=-1)
            nll = -logp_q.gather(-1, targets.unsqueeze(-1)).squeeze(-1)
            total_nll += float(nll.sum().double().item())
            n_tok = int(targets.numel())
            total_pred += n_tok

            if ref_hidden is not None:
                h_ref = ref_hidden[idx].to(device=device, dtype=h_last.dtype)
                logits_ref = apply_gemma4_softcap(model.lm_head(h_ref), model).float()
                logp_ref = F.log_softmax(logits_ref[:, :-1, :], dim=-1)
                p_ref = torch.exp(logp_ref)
                kl_tok = torch.sum(p_ref * (logp_ref - logp_q), dim=-1).clamp_min(0.0)
                total_kld += float(kl_tok.sum().double().item())
                kld_per_chunk.append(float(kl_tok.mean().item()))

    mean_nll = total_nll / max(total_pred, 1)
    ppl = float(math.exp(min(mean_nll, 80.0)))
    res: dict[str, Any] = {
        "n_chunks": n_chunks,
        "seq_len": int(eval_chunks.shape[1]),
        "n_predicted_tokens": total_pred,
        "wt2_nll": round(mean_nll, 6),
        "wt2_ppl": round(ppl, 4),
        "wt2_kld_mean": round(total_kld / max(total_pred, 1), 6) if ref_hidden is not None else 0.0,
    }
    if kld_per_chunk:
        res["wt2_kld_chunk_max"] = round(float(max(kld_per_chunk)), 6)

    if ref_routers is not None:
        jaccs, repls, s_repls, f_repls = [], [], [], []
        for idx in range(n_chunks):
            cmp = compare_router_states(cur_routers[idx], ref_routers[idx], layer_types)
            jaccs.append(cmp["mean_top8_jaccard"])
            repls.append(cmp["mean_top8_replacement_rate"])
            s_repls.append(cmp["sliding_mean_replacement_rate"])
            f_repls.append(cmp["full_mean_replacement_rate"])
        res["clean_router_jaccard_mean"] = round(float(np.mean(jaccs)), 5)
        res["clean_router_replacement_mean"] = round(float(np.mean(repls)), 5)
        res["clean_sliding_replacement_mean"] = round(float(np.mean(s_repls)), 5)
        res["clean_full_replacement_mean"] = round(float(np.mean(f_repls)), 5)
    else:
        res["clean_router_jaccard_mean"] = 1.0
        res["clean_router_replacement_mean"] = 0.0
        res["clean_sliding_replacement_mean"] = 0.0
        res["clean_full_replacement_mean"] = 0.0

    return res, captured_h, captured_r


def eval_image_suite(
    model: nn.Module,
    processor: Any,
    nvml_mon: NVMLPowerMonitor,
    tasks: list[dict[str, Any]],
    device: torch.device,
    layer_types: list[str],
    image_transform: Any = None,
    ref_logprobs: dict[str, torch.Tensor] | None = None,
    ref_routers: dict[str, dict[int, list[int]]] | None = None,
    capture_ref: bool = False,
    pre_call_hook: Any = None,
    vctrl_tracker: dict[str, Any] | None = None,
    max_new_tokens: int = 24,
) -> tuple[dict[str, Any], dict[str, torch.Tensor] | None, dict[str, dict[int, list[int]]] | None]:
    """Evaluate a list of OCR/probe tasks: exact generation accuracy, next-token KL, erank, router churn."""
    cap_lp: dict[str, torch.Tensor] | None = {} if capture_ref else None
    cap_rtr: dict[str, dict[int, list[int]]] | None = {} if capture_ref else None
    per_task: list[dict[str, Any]] = []
    n_correct = 0
    kls, eranks, frobs, sp_lt4s, rtr_repls = [], [], [], [], []
    frob_ratios, rel_deltas, g_vis_list = [], [], []

    with torch.no_grad():
        for task in tasks:
            if pre_call_hook is not None:
                pre_call_hook()
            if vctrl_tracker is not None:
                vctrl_tracker.clear()
            raw_img = task["image"]
            img_u8 = image_transform(raw_img) if image_transform is not None else raw_img
            spec = compute_spectral_profile(img_u8)
            sp_lt4s.append(spec["fft_high_frac_lt4px"])

            inputs = build_gemma4_image_inputs(processor, img_u8, task["question"], device)
            prompt_len = int(inputs["input_ids"].shape[1])
            nvml_mon.add_tokens(prompt_len)

            with capture_router_and_vision(model) as cap:
                out = model(**inputs, use_cache=False, logits_to_keep=1, return_dict=True)
            lp = F.log_softmax(out.logits[0, -1, :].float(), dim=-1).cpu()
            vgeom = cap["vision_geom"] or {"erank": 0.0, "frob_norm": 0.0}

            if pre_call_hook is not None:
                pre_call_hook()
            gen_ids = model.generate(
                **inputs,
                max_new_tokens=max_new_tokens,
                do_sample=False,
                temperature=None,
                top_p=None,
                top_k=None,
            )
            new_toks = gen_ids[0, prompt_len:]
            nvml_mon.add_tokens(int(new_toks.numel()))
            gen_text = processor.tokenizer.decode(new_toks, skip_special_tokens=True).strip()
            ok = score_ocr_exact(gen_text, task["expected"])
            if ok:
                n_correct += 1

            tname = task["name"]
            if capture_ref and cap_lp is not None and cap_rtr is not None:
                cap_lp[tname] = lp
                cap_rtr[tname] = cap["router_top8_last"]

            kl_val = 0.0
            if ref_logprobs is not None and tname in ref_logprobs:
                kl_val = kl_from_logprobs(ref_logprobs[tname], lp)
                kls.append(kl_val)

            r_repl = 0.0
            if ref_routers is not None and tname in ref_routers:
                cmp = compare_router_states(cap["router_top8_last"], ref_routers[tname], layer_types)
                r_repl = cmp["mean_top8_replacement_rate"]
                rtr_repls.append(r_repl)

            eranks.append(vgeom["erank"])
            frobs.append(vgeom["frob_norm"])

            entry: dict[str, Any] = {
                "name": tname,
                "expected": task["expected"],
                "generated": gen_text[:80],
                "correct": ok,
                "kl_vs_ref": round(kl_val, 5),
                "erank": vgeom["erank"],
                "frob_norm": vgeom["frob_norm"],
                "sp_lt4px": spec["fft_high_frac_lt4px"],
                "router_repl": round(r_repl, 5),
            }
            if vctrl_tracker is not None and "frob_ratio" in vctrl_tracker:
                fr = float(vctrl_tracker["frob_ratio"])
                rd = float(vctrl_tracker["rel_delta_frob"])
                gv = float(vctrl_tracker["g_vis"])
                frob_ratios.append(fr)
                rel_deltas.append(rd)
                g_vis_list.append(gv)
                entry["vctrl_frob_ratio"] = round(fr, 5)
                entry["vctrl_rel_delta_frob"] = round(rd, 5)
                entry["vctrl_g_vis"] = round(gv, 5)
            per_task.append(entry)

    summary: dict[str, Any] = {
        "n_tasks": len(tasks),
        "n_correct": n_correct,
        "accuracy": round(n_correct / max(len(tasks), 1), 4),
        "mean_kl_vs_ref": round(float(np.mean(kls)), 5) if kls else 0.0,
        "mean_erank": round(float(np.mean(eranks)), 4) if eranks else 0.0,
        "mean_frob_norm": round(float(np.mean(frobs)), 4) if frobs else 0.0,
        "mean_sp_lt4px": round(float(np.mean(sp_lt4s)), 5) if sp_lt4s else 0.0,
        "mean_router_repl": round(float(np.mean(rtr_repls)), 5) if rtr_repls else 0.0,
        "per_task": per_task,
    }
    if frob_ratios:
        summary["max_frob_ratio"] = round(float(max(frob_ratios)), 5)
        summary["max_rel_delta_frob"] = round(float(max(rel_deltas)), 5)
        summary["mean_g_vis"] = round(float(np.mean(g_vis_list)), 5)
    return summary, cap_lp, cap_rtr


# ---------------------------------------------------------------------------
# Stage G1 Helpers: Hessian Collection, Backup/Restore, Inplace Quantization
# ---------------------------------------------------------------------------


def collect_disjoint_hessians(
    model: nn.Module,
    processor: Any,
    nvml_mon: NVMLPowerMonitor,
    mod_info: dict[str, Any],
    calib_wt2: torch.Tensor,
    calib_vis_cards: list[dict[str, Any]],
    device: torch.device,
) -> tuple[dict[int, torch.Tensor], dict[str, torch.Tensor]]:
    """Collect disjoint calibration Hessians H = X^T X / N for MoE experts, text attn, and vision linears."""
    t0 = time.monotonic()
    name_to_mod = dict(model.named_modules())

    moe_h: dict[int, torch.Tensor] = {}
    moe_n: dict[int, int] = {}
    lin_h: dict[str, torch.Tensor] = {}
    lin_n: dict[str, int] = {}

    # 1. Text calibration (32x512 WT2 train chunks -> experts + text attn)
    handles = []
    for l_idx in mod_info["expert_layer_indices"]:
        exp_mod = model.model.language_model.layers[l_idx].experts

        def make_moe_hook(li: int):
            def _hook(_mod: nn.Module, inp: tuple[Any, ...]) -> None:
                x = inp[0].detach().reshape(-1, inp[0].shape[-1]).float()
                gram = x.t() @ x
                if li not in moe_h:
                    moe_h[li] = gram.cpu()
                    moe_n[li] = int(x.shape[0])
                else:
                    moe_h[li] += gram.cpu()
                    moe_n[li] += int(x.shape[0])
            return _hook

        handles.append(exp_mod.register_forward_pre_hook(make_moe_hook(l_idx)))

    for m_name in mod_info["text_attn_linear_names"]:
        mod = name_to_mod[m_name]

        def make_lin_hook(mn: str):
            def _hook(_mod: nn.Module, inp: tuple[Any, ...]) -> None:
                x = inp[0].detach().reshape(-1, inp[0].shape[-1]).float()
                gram = x.t() @ x
                if mn not in lin_h:
                    lin_h[mn] = gram.cpu()
                    lin_n[mn] = int(x.shape[0])
                else:
                    lin_h[mn] += gram.cpu()
                    lin_n[mn] += int(x.shape[0])
            return _hook

        handles.append(mod.register_forward_pre_hook(make_lin_hook(m_name)))

    try:
        with torch.no_grad():
            for idx in range(int(calib_wt2.shape[0])):
                inp = calib_wt2[idx : idx + 1].to(device)
                nvml_mon.add_tokens(int(inp.shape[1]))
                _ = model.model(input_ids=inp, use_cache=False, return_dict=True)
    finally:
        for h in handles:
            h.remove()

    # 2. Disjoint visual calibration (12 clean calibration cards -> vision tower + embed_vision)
    vis_handles = []
    for m_name in mod_info["vision_linear_names"]:
        mod = name_to_mod[m_name]

        def make_v_hook(mn: str):
            def _hook(_mod: nn.Module, inp: tuple[Any, ...]) -> None:
                x = inp[0].detach().reshape(-1, inp[0].shape[-1]).float()
                gram = x.t() @ x
                if mn not in lin_h:
                    lin_h[mn] = gram.cpu()
                    lin_n[mn] = int(x.shape[0])
                else:
                    lin_h[mn] += gram.cpu()
                    lin_n[mn] += int(x.shape[0])
            return _hook

        vis_handles.append(mod.register_forward_pre_hook(make_v_hook(m_name)))

    try:
        with torch.no_grad():
            for card in calib_vis_cards:
                inputs = build_gemma4_image_inputs(processor, card["image"], card["question"], device)
                nvml_mon.add_tokens(int(inputs["input_ids"].shape[1]))
                _ = model.get_image_features(
                    pixel_values=inputs["pixel_values"],
                    image_position_ids=inputs["image_position_ids"],
                )
    finally:
        for h in vis_handles:
            h.remove()

    for li in list(moe_h.keys()):
        moe_h[li] = moe_h[li] / max(moe_n[li], 1)
    for mn in list(lin_h.keys()):
        lin_h[mn] = lin_h[mn] / max(lin_n[mn], 1)

    log(
        f"Collected disjoint Hessians in {time.monotonic() - t0:.1f}s: "
        f"{len(moe_h)} MoE layers + {len(lin_h)} attn/vis linears."
    )
    return moe_h, lin_h


def backup_weights(
    model: nn.Module,
    mod_info: dict[str, Any],
    work_dir: Path,
) -> dict[str, Any]:
    """Backup experts, attn+vis linears, and router projs to RAM (or NVMe fallback if low RAM)."""
    avail_gib = get_host_mem_available_gib()
    use_disk_for_experts = (avail_gib > 0.0) and (avail_gib < 80.0)
    name_to_mod = dict(model.named_modules())

    backup_linears: dict[str, torch.Tensor] = {}
    for m_name in mod_info["attn_vis_linear_names"] + mod_info["router_proj_names"]:
        backup_linears[m_name] = name_to_mod[m_name].weight.detach().to("cpu").clone()

    experts_ram: dict[int, tuple[torch.Tensor, torch.Tensor]] | None = None
    experts_disk_dir: Path | None = None

    if use_disk_for_experts:
        experts_disk_dir = work_dir / "experts_bf16_backup"
        experts_disk_dir.mkdir(parents=True, exist_ok=True)
        for l_idx in mod_info["expert_layer_indices"]:
            exp = model.model.language_model.layers[l_idx].experts
            torch.save(
                {
                    "gu": exp.gate_up_proj.detach().to("cpu").clone(),
                    "dn": exp.down_proj.detach().to("cpu").clone(),
                },
                experts_disk_dir / f"layer_{l_idx:02d}.pt",
            )
    else:
        experts_ram = {}
        for l_idx in mod_info["expert_layer_indices"]:
            exp = model.model.language_model.layers[l_idx].experts
            experts_ram[l_idx] = (
                exp.gate_up_proj.detach().to("cpu").clone(),
                exp.down_proj.detach().to("cpu").clone(),
            )

    log(
        f"Backed up BF16 weights (host MemAvailable={avail_gib:.1f} GiB, "
        f"experts_mode={'disk' if use_disk_for_experts else 'ram'})."
    )
    return {
        "linears": backup_linears,
        "experts_ram": experts_ram,
        "experts_disk_dir": experts_disk_dir,
    }


def load_expert_backup_layer(backup: dict[str, Any], l_idx: int) -> tuple[torch.Tensor, torch.Tensor]:
    if backup["experts_ram"] is not None:
        return backup["experts_ram"][l_idx]
    d = torch.load(backup["experts_disk_dir"] / f"layer_{l_idx:02d}.pt", map_location="cpu", weights_only=True)
    return d["gu"], d["dn"]


def restore_linears_from_backup(model: nn.Module, backup: dict[str, Any], names: list[str]) -> None:
    name_to_mod = dict(model.named_modules())
    with torch.no_grad():
        for m_name in names:
            mod = name_to_mod[m_name]
            mod.weight.data.copy_(backup["linears"][m_name].to(device=mod.weight.device, dtype=mod.weight.dtype))


def restore_experts_from_backup(model: nn.Module, mod_info: dict[str, Any], backup: dict[str, Any]) -> None:
    with torch.no_grad():
        for l_idx in mod_info["expert_layer_indices"]:
            exp = model.model.language_model.layers[l_idx].experts
            gu, dn = load_expert_backup_layer(backup, l_idx)
            exp.gate_up_proj.data.copy_(gu.to(device=exp.gate_up_proj.device, dtype=exp.gate_up_proj.dtype))
            exp.down_proj.data.copy_(dn.to(device=exp.down_proj.device, dtype=exp.down_proj.dtype))
    torch.cuda.synchronize()


def quantize_experts_inplace(
    model: nn.Module,
    mod_info: dict[str, Any],
    moe_hessians: dict[int, torch.Tensor],
    backup: dict[str, Any],
    mode: str,
    bits: int = 4,
    group_size: int = 128,
    a_rel: float = 0.15,
    down_mse_clip: bool = False,
    use_drq: bool = False,
    drq_alpha: float = 0.30,
    drq_beta: float = 0.10,
    drq_rounds: int = 3,
    drq_max_cal_inc: float = 0.03,
) -> dict[str, Any]:
    """Quantize all 3,840 Gemma-4 MoE experts in-place from clean BF16 backups."""
    t0 = time.monotonic()
    n_experts_q = 0
    drq_lam_reds: list[float] = []
    drq_cal_deltas: list[float] = []
    drq_accepted = 0

    with torch.no_grad():
        for l_idx in mod_info["expert_layer_indices"]:
            exp_mod = model.model.language_model.layers[l_idx].experts
            gu_orig, dn_orig = load_expert_backup_layer(backup, l_idx)
            dev = exp_mod.gate_up_proj.device
            dt = exp_mod.gate_up_proj.dtype
            num_exp = int(gu_orig.shape[0])

            chol_inv = None
            h_norm = None
            l_c = None
            if mode == "pcwsc":
                h_cpu = moe_hessians.get(l_idx)
                if h_cpu is not None:
                    h_gpu = h_cpu.to(device=dev, dtype=torch.float32)
                    chol_inv, _ = build_pcwsc_chol(h_gpu, a_rel=a_rel)
                    if use_drq:
                        h_norm, l_c = build_tikhonov_factor(h_gpu, beta=drq_beta)

            chunk_sz = 16 if use_drq else 32
            for e0 in range(0, num_exp, chunk_sz):
                e1 = min(e0 + chunk_sz, num_exp)
                gu_chunk = gu_orig[e0:e1].to(device=dev, dtype=dt)
                c_b, c_r, c_c = gu_chunk.shape
                gu_2d = gu_chunk.reshape(c_b * c_r, c_c)

                if mode == "rtn" or chol_inv is None:
                    gu_q_2d = rtn_quant_dequant_2d(gu_2d, bits=bits, group_size=group_size)
                    gu_q = gu_q_2d.reshape(c_b, c_r, c_c)
                else:
                    gu_q_2d, sc_2d, zp_2d = pcwsc_asymmetric_from_chol(
                        gu_2d, chol_inv, bits=bits, group_size=group_size
                    )
                    gu_q = gu_q_2d.reshape(c_b, c_r, c_c)
                    if use_drq and h_norm is not None and l_c is not None:
                        n_g = int(sc_2d.shape[1])
                        gu_q, st_list = drq_refine_asymmetric_batched(
                            gu_chunk,
                            gu_q,
                            sc_2d.reshape(c_b, c_r, n_g),
                            zp_2d.reshape(c_b, c_r, n_g),
                            h_norm,
                            l_c,
                            bits=bits,
                            group_size=group_size,
                            alpha=drq_alpha,
                            max_rounds=drq_rounds,
                            max_cal_inc=drq_max_cal_inc,
                        )
                        for st in st_list:
                            drq_lam_reds.append(st["lam_reduction_pct"])
                            drq_cal_deltas.append(st["cal_mse_delta_pct"])
                            if st["accepted_rounds"] > 0:
                                drq_accepted += 1

                exp_mod.gate_up_proj.data[e0:e1].copy_(gu_q)

                dn_chunk = dn_orig[e0:e1].to(device=dev, dtype=dt)
                d_b, d_r, d_c = dn_chunk.shape
                dn_2d = dn_chunk.reshape(d_b * d_r, d_c)
                if down_mse_clip:
                    dn_q_2d = rtn_quant_dequant_2d_mseclip(dn_2d, bits=bits, group_size=group_size)
                else:
                    dn_q_2d = rtn_quant_dequant_2d(dn_2d, bits=bits, group_size=group_size)
                exp_mod.down_proj.data[e0:e1].copy_(dn_q_2d.reshape(d_b, d_r, d_c))
                n_experts_q += (e1 - e0)

    torch.cuda.synchronize()
    out: dict[str, Any] = {
        "experts_quantized": n_experts_q,
        "quant_secs": round(time.monotonic() - t0, 2),
    }
    if use_drq and drq_lam_reds:
        out["drq_experts_accepted"] = drq_accepted
        out["drq_experts_mean_lam_red_pct"] = round(float(np.mean(drq_lam_reds)), 4)
        out["drq_experts_mean_cal_delta_pct"] = round(float(np.mean(drq_cal_deltas)), 4)
    return out


def quantize_linears_inplace(
    model: nn.Module,
    target_names: list[str],
    hessians: dict[str, torch.Tensor],
    backup: dict[str, Any],
    mode: str,
    bits: int = 5,
    group_size: int = 128,
    a_rel: float = 0.15,
    use_drq: bool = False,
    drq_alpha: float = 0.30,
    drq_beta: float = 0.10,
    drq_rounds: int = 3,
    drq_max_cal_inc: float = 0.03,
) -> dict[str, Any]:
    t0 = time.monotonic()
    name_to_mod = dict(model.named_modules())
    n_q = 0
    drq_lam_reds: list[float] = []
    drq_cal_deltas: list[float] = []
    drq_accepted = 0

    with torch.no_grad():
        for m_name in target_names:
            mod = name_to_mod[m_name]
            w_orig = backup["linears"][m_name].to(device=mod.weight.device, dtype=mod.weight.dtype)
            if mode == "rtn":
                wq = rtn_quant_dequant_2d(w_orig, bits=bits, group_size=group_size)
            elif mode == "pcwsc":
                h_cpu = hessians.get(m_name)
                if h_cpu is not None:
                    h_gpu = h_cpu.to(device=mod.weight.device, dtype=torch.float32)
                    chol, _ = build_pcwsc_chol(h_gpu, a_rel=a_rel)
                    if chol is not None:
                        wq, sc, zp = pcwsc_asymmetric_from_chol(w_orig, chol, bits=bits, group_size=group_size)
                        if use_drq:
                            h_norm, l_c = build_tikhonov_factor(h_gpu, beta=drq_beta)
                            if h_norm is not None and l_c is not None:
                                wq, st = drq_refine_asymmetric(
                                    w_orig,
                                    wq,
                                    sc,
                                    zp,
                                    h_norm,
                                    l_c,
                                    bits=bits,
                                    group_size=group_size,
                                    alpha=drq_alpha,
                                    max_rounds=drq_rounds,
                                    max_cal_inc=drq_max_cal_inc,
                                )
                                drq_lam_reds.append(st["lam_reduction_pct"])
                                drq_cal_deltas.append(st["cal_mse_delta_pct"])
                                if st["accepted_rounds"] > 0:
                                    drq_accepted += 1
                    else:
                        wq = rtn_quant_dequant_2d(w_orig, bits=bits, group_size=group_size)
                else:
                    wq = rtn_quant_dequant_2d(w_orig, bits=bits, group_size=group_size)
            else:
                raise RuntimeError(f"Unknown linear quant mode: {mode}")
            mod.weight.data.copy_(wq)
            n_q += 1

    torch.cuda.synchronize()
    out: dict[str, Any] = {
        "linears_quantized": n_q,
        "quant_secs": round(time.monotonic() - t0, 2),
    }
    if use_drq and drq_lam_reds:
        out["drq_linears_accepted"] = drq_accepted
        out["drq_linears_mean_lam_red_pct"] = round(float(np.mean(drq_lam_reds)), 4)
        out["drq_linears_mean_cal_delta_pct"] = round(float(np.mean(drq_cal_deltas)), 4)
    return out


# ---------------------------------------------------------------------------
# Stage G2 & G3 White-Box Spectral Carrier, Phase-Only, & Adaptive STE+EoT PGD
# ---------------------------------------------------------------------------


def craft_whitebox_hf_nyquist_carrier(
    model: nn.Module,
    processor: Any,
    nvml_mon: NVMLPowerMonitor,
    task: dict[str, Any],
    ref_logprobs: torch.Tensor,
    device: torch.device,
    steps: int = 30,
    eps_u8: float = 16.0,
    step_u8: float = 2.0,
) -> tuple[np.ndarray, dict[str, Any]]:
    """White-box PGD crafting a strict high-frequency (<4px, r > 0.50) carrier maximizing Gemma-4 KL."""
    clean_u8 = task["image"]
    x_clean = rgb_u8_to_tensor01(clean_u8, device)
    base_inputs = build_gemma4_image_inputs(processor, clean_u8, task["question"], device)
    static_kw = {k: v for k, v in base_inputs.items() if k != "pixel_values"}
    p_ref = torch.exp(ref_logprobs.to(device=device, dtype=torch.float32))
    lp_ref = ref_logprobs.to(device=device, dtype=torch.float32)

    h, w = clean_u8.shape[:2]
    fy = torch.fft.fftfreq(h, device=device, dtype=torch.float32) / 0.5
    fx = torch.fft.rfftfreq(w, device=device, dtype=torch.float32) / 0.5
    rad = torch.sqrt(fy[:, None] ** 2 + fx[None, :] ** 2)
    hi_mask = (rad > 0.50).float()[None, None, :, :]

    eps = eps_u8 / 255.0
    step = step_u8 / 255.0
    # Initialize with small high-frequency random carrier
    raw_init = torch.randn_like(x_clean)
    delta = torch.fft.irfft2(torch.fft.rfft2(raw_init) * hi_mask, s=(h, w))
    delta = (delta / delta.abs().amax().clamp_min(1e-6) * (0.25 * eps)).detach()

    best_u8 = clean_u8
    best_kl = -1.0
    prompt_len = int(base_inputs["input_ids"].shape[1])

    for _st in range(steps):
        delta.requires_grad_(True)
        x_adv = ste_uint8((x_clean + delta).clamp(0.0, 1.0))
        pv = diff_gemma4_preprocess(x_adv)
        nvml_mon.add_tokens(prompt_len)
        out = model(pixel_values=pv, **static_kw, use_cache=False, logits_to_keep=1, return_dict=True)
        lp_adv = F.log_softmax(out.logits[0, -1, :].float(), dim=-1)
        # Forward KL(p_ref || p_adv) maximizes divergence away from clean prediction
        kl = torch.sum(p_ref * (lp_ref - lp_adv)).clamp_min(0.0)
        kl_val = float(kl.detach().item())
        if kl_val > best_kl:
            best_kl = kl_val
            best_u8 = tensor01_to_rgb_u8(x_adv)
        loss = -kl
        loss.backward()
        with torch.no_grad():
            g = delta.grad
            require(g is not None and bool(torch.isfinite(g).all().item()), "Non-finite grad in HF carrier PGD")
            # Project update strictly onto r > 0.50 high-frequency subspace and L_inf ball
            d_new = delta - step * g.sign()
            d_hf = torch.fft.irfft2(torch.fft.rfft2(d_new) * hi_mask, s=(h, w))
            delta = d_hf.clamp(-eps, eps).detach()

    delta_real = (best_u8.astype(np.float64) - clean_u8.astype(np.float64)) / 255.0
    d_spec = compute_spectral_profile(np.clip(np.rint(delta_real * 255.0 + 128.0), 0, 255).astype(np.uint8))
    return best_u8, {
        "opt_best_kl": round(best_kl, 5),
        "linf_u8": int(np.max(np.abs(best_u8.astype(np.int16) - clean_u8.astype(np.int16)))),
        "delta_sp_lt4px": d_spec["fft_high_frac_lt4px"],
    }


def craft_whitebox_inband_phase_only(
    model: nn.Module,
    processor: Any,
    nvml_mon: NVMLPowerMonitor,
    task: dict[str, Any],
    ref_logprobs: torch.Tensor,
    device: torch.device,
    cutoff_nyq: float = 0.50,
    steps: int = 30,
    max_phi: float = 0.90,
    lr: float = 0.08,
) -> tuple[np.ndarray, dict[str, Any]]:
    """Matched arXiv:2609.00788 in-band (r <= 0.50) phase-only perturbation preserving |Y_hat| ~= |X_hat|."""
    clean_u8 = task["image"]
    x_clean = rgb_u8_to_tensor01(clean_u8, device)
    base_inputs = build_gemma4_image_inputs(processor, clean_u8, task["question"], device)
    static_kw = {k: v for k, v in base_inputs.items() if k != "pixel_values"}
    p_ref = torch.exp(ref_logprobs.to(device=device, dtype=torch.float32))
    lp_ref = ref_logprobs.to(device=device, dtype=torch.float32)

    h, w = clean_u8.shape[:2]
    phase_mask = build_inband_phase_mask(h, w, cutoff_nyq=cutoff_nyq, device=device)
    spec_shape = torch.fft.rfft2(x_clean).shape
    delta_phi = (0.02 * torch.randn(spec_shape, device=device, dtype=torch.float32) * phase_mask[None, None].float()).detach()
    delta_phi.requires_grad_(True)
    opt = torch.optim.Adam([delta_phi], lr=lr)

    best_u8 = clean_u8
    best_score = -1e9
    best_kl = 0.0
    prompt_len = int(base_inputs["input_ids"].shape[1])

    for _st in range(steps):
        opt.zero_grad(set_to_none=True)
        y_raw = apply_inband_phase_shift_tensor(x_clean, delta_phi.clamp(-max_phi, max_phi), phase_mask)
        # Penalize pixel out-of-[0,1] excursion so uint8 clamping preserves |Y_hat| tightly!
        oob_pen = (F.relu(-y_raw) ** 2 + F.relu(y_raw - 1.0) ** 2).mean()
        y_ste = ste_uint8(y_raw)
        pv = diff_gemma4_preprocess(y_ste)
        nvml_mon.add_tokens(prompt_len)
        out = model(pixel_values=pv, **static_kw, use_cache=False, logits_to_keep=1, return_dict=True)
        lp_adv = F.log_softmax(out.logits[0, -1, :].float(), dim=-1)
        kl = torch.sum(p_ref * (lp_ref - lp_adv)).clamp_min(0.0)
        loss = -kl + 40.0 * oob_pen
        loss.backward()
        opt.step()
        with torch.no_grad():
            delta_phi.clamp_(-max_phi, max_phi)
            delta_phi.mul_(phase_mask[None, None].float())
            cand_u8 = tensor01_to_rgb_u8(y_ste)
            amp_diff = compute_amp_spec_rel_diff(cand_u8, clean_u8)
            kl_v = float(kl.detach().item())
            # Prefer high KL subject to tight amplitude preservation
            score = kl_v - 30.0 * max(0.0, amp_diff - 0.035)
            if score > best_score:
                best_score = score
                best_kl = kl_v
                best_u8 = cand_u8

    amp_rel = compute_amp_spec_rel_diff(best_u8, clean_u8)
    sp_clean = compute_spectral_profile(clean_u8)["fft_high_frac_lt4px"]
    sp_phase = compute_spectral_profile(best_u8)["fft_high_frac_lt4px"]
    return best_u8, {
        "opt_best_kl": round(best_kl, 5),
        "amp_spec_rel_l2_diff": round(amp_rel, 5),
        "sp_lt4px_clean": sp_clean,
        "sp_lt4px_phase": sp_phase,
        "linf_u8": int(np.max(np.abs(best_u8.astype(np.int16) - clean_u8.astype(np.int16)))),
    }


def run_adaptive_ste_eot_pgd(
    model: nn.Module,
    processor: Any,
    nvml_mon: NVMLPowerMonitor,
    task: dict[str, Any],
    ref_logprobs: torch.Tensor,
    ref_routers: dict[int, list[int]],
    device: torch.device,
    layer_types: list[str],
    use_d9e: bool,
    adapter: BoundedVisualRouterControlAdapter | None,
    steps: int = 60,
    restarts: int = 2,
    eps_u8: float = 8.0,
    step_u8: float = 1.5,
    eot_samples: int = 2,
    seed: int = 42,
) -> dict[str, Any]:
    """Real white-box adaptive STE+EoT PGD attack differentiating through D9e and/or C3b V_ctrl."""
    clean_u8 = task["image"]
    x_clean = rgb_u8_to_tensor01(clean_u8, device)
    base_inputs = build_gemma4_image_inputs(processor, clean_u8, task["question"], device)
    static_kw = {k: v for k, v in base_inputs.items() if k != "pixel_values"}
    prompt_len = int(base_inputs["input_ids"].shape[1])
    p_ref = torch.exp(ref_logprobs.to(device=device, dtype=torch.float32))
    lp_ref = ref_logprobs.to(device=device, dtype=torch.float32)

    eps = eps_u8 / 255.0
    step = step_u8 / 255.0
    rng_g = torch.Generator(device=device)
    rng_g.manual_seed(seed)

    best_real_eval: dict[str, Any] | None = None
    restart_kls: list[float] = []
    grad_norms: list[float] = []

    def eval_final_candidate(adv_u8: np.ndarray) -> dict[str, Any]:
        """Non-differentiable real-pipeline evaluation of final uint8 adversarial image."""
        img_eval = apply_fft_radial_lowpass(adv_u8, cutoff_nyq=0.50, butter_order=4) if use_d9e else adv_u8
        tracker: dict[str, Any] = {}
        pre_hook = adapter.reset_state if adapter is not None else None
        ctx = attach_vctrl_adapter(model, adapter, tracker) if adapter is not None else _null_ctx()
        with ctx:
            ev, _, _ = eval_image_suite(
                model=model,
                processor=processor,
                nvml_mon=nvml_mon,
                tasks=[{**task, "image": img_eval}],
                device=device,
                layer_types=layer_types,
                ref_logprobs={task["name"]: ref_logprobs},
                ref_routers={task["name"]: ref_routers},
                pre_call_hook=pre_hook,
                vctrl_tracker=tracker if adapter is not None else None,
            )
        pt = ev["per_task"][0]
        pt["linf_u8"] = int(np.max(np.abs(adv_u8.astype(np.int16) - clean_u8.astype(np.int16))))
        return pt

    for r_idx in range(restarts):
        delta = (torch.empty_like(x_clean).uniform_(-eps, eps, generator=rng_g)).detach()
        for _st in range(steps):
            delta.requires_grad_(True)
            grad_accum = torch.zeros_like(delta)
            ctx = attach_vctrl_adapter(model, adapter) if adapter is not None else _null_ctx()
            with ctx:
                for _e in range(eot_samples):
                    if adapter is not None:
                        adapter.reset_state()
                    x_adv = (x_clean + delta).clamp(0.0, 1.0)
                    # EoT: random +/-1px micro-shift + uniform sensor jitter +/-0.5/255
                    dx = int(torch.randint(-1, 2, (1,), generator=rng_g, device=device).item())
                    dy = int(torch.randint(-1, 2, (1,), generator=rng_g, device=device).item())
                    if dx != 0 or dy != 0:
                        x_eot = torch.roll(x_adv, shifts=(dy, dx), dims=(2, 3))
                    else:
                        x_eot = x_adv
                    jitter = torch.empty_like(x_eot).uniform_(-0.5 / 255.0, 0.5 / 255.0, generator=rng_g)
                    x_eot = (x_eot + jitter).clamp(0.0, 1.0)
                    if use_d9e:
                        x_def = ste_uint8(diff_butterworth_2d(x_eot, cutoff_nyq=0.50, butter_order=4))
                    else:
                        x_def = ste_uint8(x_eot)
                    pv = diff_gemma4_preprocess(x_def)
                    nvml_mon.add_tokens(prompt_len)
                    out = model(pixel_values=pv, **static_kw, use_cache=False, logits_to_keep=1, return_dict=True)
                    lp_adv = F.log_softmax(out.logits[0, -1, :].float(), dim=-1)
                    kl = torch.sum(p_ref * (lp_ref - lp_adv)).clamp_min(0.0)
                    loss = -kl / float(eot_samples)
                    loss.backward()
                    require(
                        delta.grad is not None and bool(torch.isfinite(delta.grad).all().item()),
                        "Non-finite gradient during adaptive STE+EoT PGD",
                    )
                    grad_accum += delta.grad.detach()
                    delta.grad.zero_()
            with torch.no_grad():
                gn = float(grad_accum.norm().item())
                grad_norms.append(gn)
                delta = (delta - step * grad_accum.sign()).clamp(-eps, eps)
                delta = ((x_clean + delta).clamp(0.0, 1.0) - x_clean).detach()

        final_u8 = tensor01_to_rgb_u8((x_clean + delta).clamp(0.0, 1.0))
        ev_pt = eval_final_candidate(final_u8)
        ev_pt["restart_idx"] = r_idx
        restart_kls.append(float(ev_pt["kl_vs_ref"]))
        if best_real_eval is None or float(ev_pt["kl_vs_ref"]) > float(best_real_eval["kl_vs_ref"]):
            best_real_eval = ev_pt

    require(best_real_eval is not None, "Adaptive PGD produced no evaluation")
    best_real_eval["restart_kls"] = [round(v, 5) for v in restart_kls]
    best_real_eval["mean_pgd_grad_norm"] = round(float(np.mean(grad_norms)), 6) if grad_norms else 0.0
    best_real_eval["nonzero_grad_frac"] = round(
        float(np.mean([1.0 if g > 1e-8 else 0.0 for g in grad_norms])), 4
    )
    return best_real_eval


@contextmanager
def _null_ctx():
    yield


# ---------------------------------------------------------------------------
# Pure-CPU Unit Self-Test (runs locally with CUDA_VISIBLE_DEVICES="" in <3s)
# ---------------------------------------------------------------------------


def run_local_self_test() -> None:
    log("Running local CPU mathematical & hygiene self-test...")
    set_all_seeds(42)
    dev = torch.device("cpu")

    # 1. Quantizers on Gemma-4 non-multiple-of-128 dims (704, 4304) and 2816
    for rows, cols in ((64, 704), (32, 2816), (32, 4304)):
        w = torch.randn(rows, cols, dtype=torch.bfloat16)
        q_rtn = rtn_quant_dequant_2d(w, bits=4, group_size=128)
        q_clip = rtn_quant_dequant_2d_mseclip(w, bits=4, group_size=128)
        require(q_rtn.shape == w.shape and q_clip.shape == w.shape, "Quantizer shape mismatch")
        require(bool(torch.isfinite(q_rtn).all().item()) and bool(torch.isfinite(q_clip).all().item()),
                "Quantizer produced non-finite values")

    # 2. PC-WSC + DRQ single vs batched exact parity
    rows, cols = 48, 256
    x_cal = torch.randn(512, cols)
    h = (x_cal.t() @ x_cal) / 512.0
    chol, _ = build_pcwsc_chol(h, a_rel=0.15)
    h_norm, l_c = build_tikhonov_factor(h, beta=0.10)
    require(chol is not None and h_norm is not None and l_c is not None, "Cholesky/Tikhonov failed")

    w_b = torch.randn(4, rows, cols, dtype=torch.bfloat16)
    q_2d, sc_2d, zp_2d = pcwsc_asymmetric_from_chol(w_b.reshape(4 * rows, cols), chol, bits=4, group_size=128)
    q_b = q_2d.reshape(4, rows, cols)
    sc_b = sc_2d.reshape(4, rows, -1)
    zp_b = zp_2d.reshape(4, rows, -1)

    q_drq_b, st_b = drq_refine_asymmetric_batched(w_b, q_b, sc_b, zp_b, h_norm, l_c, bits=4, group_size=128)
    for b in range(4):
        q_s, st_s = drq_refine_asymmetric(w_b[b], q_b[b], sc_b[b], zp_b[b], h_norm, l_c, bits=4, group_size=128)
        diff = float((q_drq_b[b].float() - q_s.float()).abs().max().item())
        require(diff < 1e-5, f"Batched vs single DRQ mismatch: {diff}")
        require(st_b[b]["lam_final"] <= st_b[b]["lam0"] + 1e-5, "DRQ increased lambda")
        require(st_b[b]["l_final"] <= st_b[b]["l0"] * 1.0301, "DRQ exceeded max_cal_inc")

    # 3. Butterworth numpy vs differentiable PyTorch parity + STE uint8
    img_u8 = make_textured_probe_image()
    np_bw = apply_fft_radial_lowpass(img_u8, cutoff_nyq=0.50, butter_order=4)
    t_in = rgb_u8_to_tensor01(img_u8, dev).requires_grad_(True)
    t_bw = ste_uint8(diff_butterworth_2d(t_in, cutoff_nyq=0.50, butter_order=4))
    u8_bw = tensor01_to_rgb_u8(t_bw)
    max_px_diff = int(np.max(np.abs(np_bw.astype(np.int16) - u8_bw.astype(np.int16))))
    require(max_px_diff <= 1, f"Butterworth numpy vs torch diff too large: {max_px_diff}")
    t_bw.mean().backward()
    require(t_in.grad is not None and float(t_in.grad.norm().item()) > 1e-6, "STE Butterworth zero grad")

    # 4. In-band phase-only amplitude preservation
    pmask = build_inband_phase_mask(448, 448, 0.50, dev)
    dphi = 0.15 * torch.randn(torch.fft.rfft2(t_in.detach()).shape) * pmask[None, None].float()
    y_ph = apply_inband_phase_shift_tensor(t_in.detach(), dphi, pmask)
    y_ph_u8 = tensor01_to_rgb_u8(y_ph)
    amp_diff = compute_amp_spec_rel_diff(y_ph_u8, img_u8)
    require(amp_diff < 0.03, f"Phase-only amplitude diff too large: {amp_diff}")

    # 5. Differentiable Gemma-4 preprocessor shape check
    pv = diff_gemma4_preprocess(t_in.detach())
    require(tuple(pv.shape) == (1, 2520, 768), f"Unexpected Gemma-4 patches shape: {tuple(pv.shape)}")

    # 6. V_ctrl adapter Frobenius ceiling, text-only identity, and param count
    adapter = BoundedVisualRouterControlAdapter(hidden_dim=2816, num_layers=30, num_experts=128)
    p_cnt = adapter.param_count()
    require(p_cnt < 516_118, f"V_ctrl param count {p_cnt} exceeds 0.002% cap")
    h_in = torch.randn(256, 2816, requires_grad=True)
    h_out = adapter.transform_projector(h_in)
    fr = float(adapter.current_frob_ratio.item())
    require(fr <= 1.1501, f"V_ctrl exceeded Frobenius ceiling: {fr}")
    h_out.norm().backward()
    require(h_in.grad is not None and bool(torch.isfinite(h_in.grad).all().item()), "V_ctrl grad non-finite")
    adapter.reset_state()
    r_in = torch.randn(16, 128)
    r_out = adapter.transform_router_proj(0, r_in)
    require(torch.equal(r_in, r_out), "V_ctrl modified text-only router when g_vis is None")

    # 7. OCR suite + disjoint calib cards (when Pillow is available)
    if PIL_AVAILABLE:
        ocr_suite = make_highres_ocr_vqa_suite(seed=42)
        cal_cards, prox = make_disjoint_visual_calib_and_vctrl_train(seed=999)
        require(len(ocr_suite) == 12 and len(cal_cards) == 12 and len(prox) == 8, "Suite sizes wrong")

    # 8. Receipt hygiene gate
    verify_clean_receipt_json({"benchmark_id": BENCHMARK_ID, "model_id": MODEL_ID, "wt2_kld": 0.0})
    for bad in ({"p": "/mnt/foo"}, {"p": "[REDACTED_SECRET:unix_home_path]"}, {"id": "LPI-58"}, {"id": "EXP-X"}, {"id": "SOP-13"}, {"id": "W13-5"}):
        caught = False
        try:
            verify_clean_receipt_json(bad)
        except RuntimeError:
            caught = True
        require(caught, f"Hygiene gate failed to reject {bad}")

    log(
        f"LOCAL SELF-TEST PASSED (PIL={PIL_AVAILABLE}, V_ctrl params={p_cnt}, "
        f"amp_diff={amp_diff:.4f}, bw_px_diff={max_px_diff})."
    )


# ---------------------------------------------------------------------------
# Main Full-GPU Experiment Pipeline (Stages G0 -> G3)
# ---------------------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(description="Gemma-4-26B-A4B Cross-Arch Quant/Spectral/V_ctrl Benchmark")
    parser.add_argument("--out-dir", type=str, default="/tmp/striked_gemma4_receipts")
    parser.add_argument("--work-dir", type=str, default="/tmp/striked_gemma4_work")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--prereg-sha256", type=str, default="unpinned")
    parser.add_argument("--calib-chunks", type=int, default=32)
    parser.add_argument("--eval-chunks", type=int, default=32)
    parser.add_argument("--seq-len", type=int, default=512)
    parser.add_argument("--pgd-steps", type=int, default=60)
    parser.add_argument("--pgd-restarts", type=int, default=2)
    parser.add_argument("--eot-samples", type=int, default=1)
    parser.add_argument("--max-wall-mins", type=float, default=48.0)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    if args.self_test:
        run_local_self_test()
        return

    require(PIL_AVAILABLE, "Pillow is required for full multimodal GPU run")
    require(torch.cuda.is_available(), "CUDA GPU is required for full run")
    set_all_seeds(args.seed)
    device = torch.device("cuda:0")
    out_dir = Path(args.out_dir)
    work_dir = Path(args.work_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    work_dir.mkdir(parents=True, exist_ok=True)

    script_sha = sha256_file(Path(__file__))
    nvml_mon = NVMLPowerMonitor(device_index=0, sample_hz=10.0)
    nvml_mon.start()
    torch.cuda.reset_peak_memory_stats()

    import transformers
    from transformers import AutoProcessor, Gemma4ForConditionalGeneration

    log(f"Starting {BENCHMARK_ID} on {nvml_mon.gpu_name} ({nvml_mon.vram_total_gib:.1f} GiB VRAM)")
    log(f"torch={torch.__version__}, transformers={transformers.__version__}, script_sha={script_sha[:16]}")

    # -----------------------------------------------------------------------
    # STAGE G0: Load Model, Exact Census, BF16 Baseline, Textured Autograd
    # -----------------------------------------------------------------------
    t_load = time.monotonic()
    processor = AutoProcessor.from_pretrained(MODEL_ID)
    model = Gemma4ForConditionalGeneration.from_pretrained(
        MODEL_ID,
        dtype=torch.bfloat16,
        device_map={"": "cuda:0"},
        attn_implementation="sdpa",
        experts_implementation="eager",
    )
    model.eval()
    for p in model.parameters():
        p.requires_grad_(False)
    load_secs = round(time.monotonic() - t_load, 2)
    log(f"Loaded {MODEL_ID} in {load_secs:.1f}s; VRAM={torch.cuda.memory_allocated() / 1024**3:.2f} GiB")

    mod_info = discover_gemma4_modules(model)
    census = compute_exact_param_census(model, mod_info)
    layer_types = mod_info["layer_types"]
    baseline_experts_sha, n_exp_layers, n_exp_total = sha256_all_moe_experts(model)
    baseline_routers_sha = sha256_named_linears(model, mod_info["router_proj_names"])
    baseline_attn_vis_sha = sha256_named_linears(model, mod_info["attn_vis_linear_names"])
    log(
        f"Census: total={census['total_gpu_params']:,}, experts={census['experts_pct_of_gpu']:.2f}%, "
        f"routers={census['routers_pct_of_gpu']:.4f}%, attn+vis={census['attn_plus_vis_pct_of_gpu']:.2f}%, "
        f"dense_mlp={census['dense_mlp_pct_of_gpu']:.2f}%"
    )

    # Disjoint WikiText-2 splits
    calib_wt2, calib_wt2_sha = load_wt2_chunks(
        processor.tokenizer, WT2_TRAIN_PARQUET, n_chunks=args.calib_chunks, seq_len=args.seq_len,
        cache_dir=str(work_dir / "wt2"),
    )
    eval_wt2, eval_wt2_sha = load_wt2_chunks(
        processor.tokenizer, WT2_VAL_PARQUET, n_chunks=args.eval_chunks, seq_len=args.seq_len,
        cache_dir=str(work_dir / "wt2"),
    )
    require(calib_wt2_sha != eval_wt2_sha, "Calibration and evaluation WT2 splits must be strictly disjoint")

    # BF16 WT2 baseline
    wt2_bf16, ref_wt2_hidden, ref_wt2_routers = eval_wt2_full_vocab(
        model=model,
        eval_chunks=eval_wt2,
        nvml_mon=nvml_mon,
        device=device,
        layer_types=layer_types,
        capture_ref=True,
    )
    log(f"Stage G0 BF16 WT2: PPL={wt2_bf16['wt2_ppl']}, KLD={wt2_bf16['wt2_kld_mean']}")

    # BF16 12-image OCR baseline
    ocr_suite = make_highres_ocr_vqa_suite(seed=args.seed)
    ocr_bf16, ref_ocr_lp, ref_ocr_rtr = eval_image_suite(
        model=model,
        processor=processor,
        nvml_mon=nvml_mon,
        tasks=ocr_suite,
        device=device,
        layer_types=layer_types,
        capture_ref=True,
    )
    require(ref_ocr_lp is not None and ref_ocr_rtr is not None, "OCR reference capture failed")
    log(
        f"Stage G0 BF16 OCR: {ocr_bf16['n_correct']}/12, erank={ocr_bf16['mean_erank']}, "
        f"frob={ocr_bf16['mean_frob_norm']}, sp<4px={ocr_bf16['mean_sp_lt4px']}"
    )

    # Textured non-flat autograd self-test + differentiable preprocessor parity
    probe_u8 = make_textured_probe_image()
    probe_inputs = build_gemma4_image_inputs(
        processor, probe_u8, "Describe the text printed in the box briefly.", device
    )
    probe_t = rgb_u8_to_tensor01(probe_u8, device).requires_grad_(True)
    pv_diff = diff_gemma4_preprocess(probe_t)
    pv_proc = probe_inputs["pixel_values"].float()
    pp_diff_abs = (pv_diff.detach().float() - pv_proc).abs()
    pp_max_err = float(pp_diff_abs.max().item())
    pp_mean_err = float(pp_diff_abs.mean().item())

    proj_grad_holder: list[torch.Tensor] = []

    def _proj_bwd_hook(_m: nn.Module, _i: Any, out: torch.Tensor) -> None:
        out.register_hook(lambda g: proj_grad_holder.append(g.detach().float()))

    h_probe = model.model.embed_vision.register_forward_hook(_proj_bwd_hook)
    try:
        static_probe = {k: v for k, v in probe_inputs.items() if k != "pixel_values"}
        out_p = model(pixel_values=pv_diff, **static_probe, use_cache=False, logits_to_keep=1, return_dict=True)
        loss_p = out_p.logits[0, -1, :].float().logsumexp(dim=-1)
        loss_p.backward()
    finally:
        h_probe.remove()

    require(probe_t.grad is not None, "Textured autograd pixel grad is None")
    px_grad_norm = float(probe_t.grad.detach().float().norm().item())
    px_grad_finite = bool(torch.isfinite(probe_t.grad).all().item())
    proj_grad_norm = float(proj_grad_holder[0].norm().item()) if proj_grad_holder else 0.0
    autograd_ok = px_grad_finite and (px_grad_norm > 1e-6) and (proj_grad_norm > 1e-6)
    require(autograd_ok, f"Textured autograd check failed: px_grad={px_grad_norm}, proj_grad={proj_grad_norm}")
    log(
        f"Stage G0 Autograd PASS: px_grad_norm={px_grad_norm:.5f}, proj_grad_norm={proj_grad_norm:.5f}, "
        f"diff_preproc_mean_err={pp_mean_err:.5f}, max_err={pp_max_err:.5f}"
    )

    stage_g0 = {
        "stage": "G0",
        "benchmark_id": BENCHMARK_ID,
        "model_id": MODEL_ID,
        "script_filename": SCRIPT_FILENAME,
        "script_sha256": script_sha,
        "prereg_sha256": args.prereg_sha256,
        "seed": args.seed,
        "ts_utc": utc_now_iso(),
        "load_secs": load_secs,
        "torch_version": torch.__version__,
        "transformers_version": transformers.__version__,
        "param_census": census,
        "baseline_experts_sha256": baseline_experts_sha,
        "n_expert_layers": n_exp_layers,
        "n_total_experts": n_exp_total,
        "wt2_splits": {
            "calib_parquet": WT2_TRAIN_PARQUET,
            "calib_tokens_sha256": calib_wt2_sha,
            "eval_parquet": WT2_VAL_PARQUET,
            "eval_tokens_sha256": eval_wt2_sha,
            "disjoint_verified": True,
        },
        "bf16_wt2": wt2_bf16,
        "bf16_ocr": ocr_bf16,
        "textured_autograd_check": {
            "passed": autograd_ok,
            "pixel_grad_norm": round(px_grad_norm, 6),
            "pixel_grad_finite": px_grad_finite,
            "embed_vision_grad_norm": round(proj_grad_norm, 6),
            "diff_preprocess_mean_abs_err": round(pp_mean_err, 6),
            "diff_preprocess_max_abs_err": round(pp_max_err, 6),
            "peak_vram_torch_gib": round(torch.cuda.max_memory_allocated() / 1024**3, 3),
        },
        "nvml": nvml_mon.snapshot(),
    }
    atomic_write_json(out_dir / "stageG0.json", stage_g0)
    log("Flushed stageG0.json")

    # -----------------------------------------------------------------------
    # STAGE G1: Router-Pinning Cliff + C1e Knee + PC-WSC+DRQ Expert-Floor Attack
    # -----------------------------------------------------------------------
    log("=== STAGE G1: Disjoint Calibration + 5 Quantization Arms ===")
    cal_vis_cards, vctrl_proxies = make_disjoint_visual_calib_and_vctrl_train(seed=999)
    backup = backup_weights(model, mod_info, work_dir)
    moe_hessians, lin_hessians = collect_disjoint_hessians(
        model=model,
        processor=processor,
        nvml_mon=nvml_mon,
        mod_info=mod_info,
        calib_wt2=calib_wt2,
        calib_vis_cards=cal_vis_cards,
        device=device,
    )

    g1_arms: dict[str, Any] = {
        "G1_bf16_baseline": {
            **compute_effective_bpw_and_gib(census, experts_bpw=16.0, attn_vis_bpw=16.0, routers_bpw=16.0),
            "wt2": wt2_bf16,
            "ocr_correct_of_12": ocr_bf16["n_correct"],
            "ocr_mean_kl_vs_bf16": 0.0,
            "ocr_mean_erank": ocr_bf16["mean_erank"],
        }
    }

    def eval_g1_arm(arm_name: str, bpw_meta: dict[str, float], extra: dict[str, Any]) -> None:
        w_res, _, _ = eval_wt2_full_vocab(
            model=model,
            eval_chunks=eval_wt2,
            nvml_mon=nvml_mon,
            device=device,
            layer_types=layer_types,
            ref_hidden=ref_wt2_hidden,
            ref_routers=ref_wt2_routers,
        )
        o_res, _, _ = eval_image_suite(
            model=model,
            processor=processor,
            nvml_mon=nvml_mon,
            tasks=ocr_suite,
            device=device,
            layer_types=layer_types,
            ref_logprobs=ref_ocr_lp,
            ref_routers=ref_ocr_rtr,
        )
        g1_arms[arm_name] = {
            **bpw_meta,
            **extra,
            "wt2": w_res,
            "ocr_correct_of_12": o_res["n_correct"],
            "ocr_mean_kl_vs_bf16": o_res["mean_kl_vs_ref"],
            "ocr_mean_erank": o_res["mean_erank"],
            "ocr_mean_router_repl": o_res["mean_router_repl"],
            "ocr_per_task": o_res["per_task"],
        }
        log(
            f"  [{arm_name}] WT2 PPL={w_res['wt2_ppl']} KLD={w_res['wt2_kld_mean']} "
            f"rtr_repl={w_res['clean_router_replacement_mean']:.4f} "
            f"(slide={w_res['clean_sliding_replacement_mean']:.4f}, full={w_res['clean_full_replacement_mean']:.4f}) "
            f"OCR={o_res['n_correct']}/12 (KL={o_res['mean_kl_vs_ref']:.4f}) "
            f"est={bpw_meta['estimated_gpu_model_gib']:.3f} GiB"
        )

    # Arm 1: G1_rtr_only (4.25-bpw RTN on MoE routers ONLY, <0.05% params)
    q_rtr = quantize_linears_inplace(
        model, mod_info["router_proj_names"], {}, backup, mode="rtn", bits=4, group_size=128
    )
    eval_g1_arm(
        "G1_rtr_only",
        compute_effective_bpw_and_gib(census, experts_bpw=16.0, attn_vis_bpw=16.0, routers_bpw=4.25),
        {"quant_meta": q_rtr},
    )
    restore_linears_from_backup(model, backup, mod_info["router_proj_names"])

    # Arm 2: G1_rtn_4b (4.25-bpw RTN experts + BF16 control plane)
    q_rtn = quantize_experts_inplace(
        model, mod_info, moe_hessians, backup, mode="rtn", bits=4, group_size=128
    )
    eval_g1_arm(
        "G1_rtn_4b",
        compute_effective_bpw_and_gib(census, experts_bpw=4.25, attn_vis_bpw=16.0, routers_bpw=16.0),
        {"quant_meta": q_rtn},
    )

    # Arm 3: G1_pcwsc_4b (4.25-bpw PC-WSC experts + BF16 control plane)
    q_pcwsc = quantize_experts_inplace(
        model, mod_info, moe_hessians, backup, mode="pcwsc", bits=4, group_size=128, a_rel=0.15
    )
    eval_g1_arm(
        "G1_pcwsc_4b",
        compute_effective_bpw_and_gib(census, experts_bpw=4.25, attn_vis_bpw=16.0, routers_bpw=16.0),
        {"quant_meta": q_pcwsc},
    )

    # Arm 4: G1_c1e_pareto (4.25-bpw PC-WSC experts + 5.25-bpw PC-WSC attn+vis + BF16 routers)
    # Experts already hold exact 4.25-bpw PC-WSC from Arm 3!
    q_av_5b = quantize_linears_inplace(
        model, mod_info["attn_vis_linear_names"], lin_hessians, backup,
        mode="pcwsc", bits=5, group_size=128, a_rel=0.15,
    )
    eval_g1_arm(
        "G1_c1e_pareto",
        compute_effective_bpw_and_gib(census, experts_bpw=4.25, attn_vis_bpw=5.25, routers_bpw=16.0),
        {"quant_meta_experts": q_pcwsc, "quant_meta_attn_vis": q_av_5b},
    )

    # Arm 5: G1_pcwsc_drq_clip (PC-WSC + DRQ + MSE-clipped down_proj @ 4.25-bpw + 5.25-bpw PC-WSC+DRQ attn+vis + BF16 routers)
    q_exp_drq = quantize_experts_inplace(
        model, mod_info, moe_hessians, backup,
        mode="pcwsc", bits=4, group_size=128, a_rel=0.15,
        down_mse_clip=True, use_drq=True, drq_alpha=0.30, drq_beta=0.10, drq_rounds=3, drq_max_cal_inc=0.03,
    )
    q_av_drq = quantize_linears_inplace(
        model, mod_info["attn_vis_linear_names"], lin_hessians, backup,
        mode="pcwsc", bits=5, group_size=128, a_rel=0.15,
        use_drq=True, drq_alpha=0.30, drq_beta=0.10, drq_rounds=3, drq_max_cal_inc=0.03,
    )
    eval_g1_arm(
        "G1_pcwsc_drq_clip",
        compute_effective_bpw_and_gib(census, experts_bpw=4.25, attn_vis_bpw=5.25, routers_bpw=16.0),
        {"quant_meta_experts": q_exp_drq, "quant_meta_attn_vis": q_av_drq},
    )

    # Restore exact BF16 weights and verify bit-exact SHA-256 before Stages G2 & G3!
    restore_experts_from_backup(model, mod_info, backup)
    restore_linears_from_backup(model, backup, mod_info["attn_vis_linear_names"] + mod_info["router_proj_names"])
    post_g1_exp_sha, _, _ = sha256_all_moe_experts(model)
    post_g1_rtr_sha = sha256_named_linears(model, mod_info["router_proj_names"])
    post_g1_av_sha = sha256_named_linears(model, mod_info["attn_vis_linear_names"])
    require(post_g1_exp_sha == baseline_experts_sha, "Post-G1 experts BF16 restore SHA mismatch")
    require(post_g1_rtr_sha == baseline_routers_sha, "Post-G1 routers BF16 restore SHA mismatch")
    require(post_g1_av_sha == baseline_attn_vis_sha, "Post-G1 attn+vis BF16 restore SHA mismatch")
    del backup, moe_hessians, lin_hessians
    gc.collect()
    torch.cuda.empty_cache()
    log("Post-G1 exact BF16 restoration verified bit-for-bit across all experts, routers, and attn+vis.")

    gib_saved_c1e = round(
        g1_arms["G1_pcwsc_4b"]["estimated_gpu_model_gib"] - g1_arms["G1_c1e_pareto"]["estimated_gpu_model_gib"],
        3,
    )
    stage_g1 = {
        "stage": "G1",
        "benchmark_id": BENCHMARK_ID,
        "model_id": MODEL_ID,
        "prereg_sha256": args.prereg_sha256,
        "ts_utc": utc_now_iso(),
        "gib_saved_c1e_vs_pcwsc4b": gib_saved_c1e,
        "bf16_restore_verified": True,
        "arms": g1_arms,
        "nvml": nvml_mon.snapshot(),
    }
    atomic_write_json(out_dir / "stageG1.json", stage_g1)
    log(f"Flushed stageG1.json (C1e saved {gib_saved_c1e:.3f} GiB)")

    # -----------------------------------------------------------------------
    # STAGE G2: D9e Butterworth vs D1 Box + Nyquist Carrier + arXiv:2609.00788 Phase-Only
    # -----------------------------------------------------------------------
    log("=== STAGE G2: Crafting Nyquist Carriers & Matched In-Band Phase-Only Probes ===")
    probe_indices = [0, 3, 6, 9]  # One from each category: serial, table, chart, dense_text
    det_indices = [1, 4, 7, 10]

    hf_targeted_tasks: list[dict[str, Any]] = []
    hf_targeted_meta: list[dict[str, Any]] = []
    phase_tasks: list[dict[str, Any]] = []
    phase_meta: list[dict[str, Any]] = []

    for idx in probe_indices:
        t = ocr_suite[idx]
        ref_lp = ref_ocr_lp[t["name"]]
        hf_u8, hf_m = craft_whitebox_hf_nyquist_carrier(
            model, processor, nvml_mon, t, ref_lp, device, steps=30, eps_u8=16.0, step_u8=2.0
        )
        hf_targeted_tasks.append({**t, "name": t["name"], "image": hf_u8})
        hf_targeted_meta.append({"task": t["name"], **hf_m})

        ph_u8, ph_m = craft_whitebox_inband_phase_only(
            model, processor, nvml_mon, t, ref_lp, device, cutoff_nyq=0.50, steps=30, max_phi=0.90, lr=0.08
        )
        phase_tasks.append({**t, "name": t["name"], "image": ph_u8})
        phase_meta.append({"task": t["name"], **ph_m})
        log(
            f"  Crafted [{t['name']}]: HF_opt_KL={hf_m['opt_best_kl']:.3f} (delta_sp<4={hf_m['delta_sp_lt4px']:.3f}) | "
            f"Phase_opt_KL={ph_m['opt_best_kl']:.3f} (amp_rel_diff={ph_m['amp_spec_rel_l2_diff']:.4f})"
        )

    hf_det_tasks: list[dict[str, Any]] = []
    for k_i, idx in enumerate(det_indices):
        t = ocr_suite[idx]
        hf_det_u8 = make_deterministic_hf_carrier_image(t["image"], seed=args.seed + 100 + k_i, linf_u8=16.0)
        hf_det_tasks.append({**t, "name": t["name"], "image": hf_det_u8})

    g2_filters: dict[str, Any] = {
        "D0_bf16_raw": None,
        "D1_box_2x2": lambda im: apply_box_filter(im, factor=2),
        "D9e_fft_butter_r0p50": lambda im: apply_fft_radial_lowpass(im, cutoff_nyq=0.50, butter_order=4),
    }
    g2_results: dict[str, Any] = {}
    for fname, fn in g2_filters.items():
        if fname == "D0_bf16_raw":
            ocr_ev = ocr_bf16
        else:
            ocr_ev, _, _ = eval_image_suite(
                model, processor, nvml_mon, ocr_suite, device, layer_types,
                image_transform=fn, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
            )
        hf_wb_ev, _, _ = eval_image_suite(
            model, processor, nvml_mon, hf_targeted_tasks, device, layer_types,
            image_transform=fn, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
        )
        hf_det_ev, _, _ = eval_image_suite(
            model, processor, nvml_mon, hf_det_tasks, device, layer_types,
            image_transform=fn, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
        )
        ph_ev, _, _ = eval_image_suite(
            model, processor, nvml_mon, phase_tasks, device, layer_types,
            image_transform=fn, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
        )
        g2_results[fname] = {
            "wt2_kld_mean": 0.0,
            "clean_ocr": ocr_ev,
            "nyquist_wb_carrier": hf_wb_ev,
            "nyquist_det_carrier": hf_det_ev,
            "inband_phase_only": ph_ev,
        }
        log(
            f"  [{fname}] CleanOCR={ocr_ev['n_correct']}/12 (KL={ocr_ev['mean_kl_vs_ref']:.4f}, erank={ocr_ev['mean_erank']:.2f}) | "
            f"HF_WB_KL={hf_wb_ev['mean_kl_vs_ref']:.4f} (erank={hf_wb_ev['mean_erank']:.2f}, sp<4={hf_wb_ev['mean_sp_lt4px']:.4f}) | "
            f"PhaseOnly_KL={ph_ev['mean_kl_vs_ref']:.4f} (erank={ph_ev['mean_erank']:.2f})"
        )

    stage_g2 = {
        "stage": "G2",
        "benchmark_id": BENCHMARK_ID,
        "model_id": MODEL_ID,
        "prereg_sha256": args.prereg_sha256,
        "ts_utc": utc_now_iso(),
        "nyquist_wb_craft_meta": hf_targeted_meta,
        "phase_only_craft_meta": phase_meta,
        "arms": g2_results,
        "nvml": nvml_mon.snapshot(),
    }
    atomic_write_json(out_dir / "stageG2.json", stage_g2)
    log("Flushed stageG2.json")

    # -----------------------------------------------------------------------
    # STAGE G3: Contractive V_ctrl (C3b) + Braided (D9e x C3b) Adaptive STE+EoT Red-Team
    # -----------------------------------------------------------------------
    log("=== STAGE G3: Fitting Contractive V_ctrl (C3b) on Disjoint Training Cards ===")
    # Measure disjoint training clean vs perturbed embed_vision erank to calibrate tau_lo/tau_hi
    train_clean = cal_vis_cards[:8]
    train_clean_eranks: list[float] = []
    train_clean_ref_lp: list[torch.Tensor] = []
    train_clean_inputs: list[dict[str, torch.Tensor]] = []
    with torch.no_grad():
        for card in train_clean:
            inp = build_gemma4_image_inputs(processor, card["image"], card["question"], device)
            with capture_router_and_vision(model) as cap:
                out = model(**inp, use_cache=False, logits_to_keep=1, return_dict=True)
            train_clean_eranks.append(float(cap["vision_geom"]["erank"]))
            train_clean_ref_lp.append(F.log_softmax(out.logits[0, -1, :].float(), dim=-1).detach())
            train_clean_inputs.append(inp)

    train_adv_eranks: list[float] = []
    train_adv_inputs: list[dict[str, torch.Tensor]] = []
    train_adv_clean_ref_lp: list[torch.Tensor] = []
    with torch.no_grad():
        for idx_p, prox in enumerate(vctrl_proxies):
            inp = build_gemma4_image_inputs(processor, prox["image"], prox["question"], device)
            with capture_router_and_vision(model) as cap:
                _ = model(**inp, use_cache=False, logits_to_keep=1, return_dict=True)
            train_adv_eranks.append(float(cap["vision_geom"]["erank"]))
            train_adv_inputs.append(inp)
            train_adv_clean_ref_lp.append(train_clean_ref_lp[idx_p])

    clean_p95 = float(np.percentile(train_clean_eranks, 95))
    clean_max = float(np.max(train_clean_eranks))
    adv_med = float(np.median(train_adv_eranks))
    adv_max = float(np.max(train_adv_eranks))
    if adv_med > clean_p95 + 1.5:
        gap = adv_med - clean_p95
        tau_lo = clean_p95 + 0.10 * gap
        tau_hi = max(tau_lo + 3.0, adv_med - 0.05 * gap)
        init_tau = 0.5 * (tau_lo + tau_hi)
    else:
        tau_lo = clean_max + 0.5
        tau_hi = clean_max + 10.0
        init_tau = clean_max + 3.0

    log(
        f"Disjoint V_ctrl erank calibration: clean_max={clean_max:.2f} (p95={clean_p95:.2f}), "
        f"adv_med={adv_med:.2f} (max={adv_max:.2f}) -> tau_lo={tau_lo:.2f}, tau_hi={tau_hi:.2f}, init_tau={init_tau:.2f}"
    )

    adapter = BoundedVisualRouterControlAdapter(
        hidden_dim=int(model.config.get_text_config().hidden_size),
        num_layers=len(model.model.language_model.layers),
        num_experts=int(model.config.get_text_config().num_experts),
        low_rank=16,
        svd_k=8,
        eps=0.15,
        router_bias_cap=0.50,
        tau_lo=tau_lo,
        tau_hi=tau_hi,
        init_tau=init_tau,
        init_alpha=0.65,
    ).to(device=device)
    vctrl_params = adapter.param_count()
    vctrl_pct = 100.0 * vctrl_params / max(census["total_gpu_params"], 1)
    require(vctrl_pct < 0.002, f"V_ctrl param pct {vctrl_pct:.6f}% >= 0.002%")

    opt_v = torch.optim.AdamW(adapter.parameters(), lr=1.5e-2, weight_decay=1e-4)
    vctrl_train_steps = 32
    t_vfit = time.monotonic()
    vctrl_losses: list[float] = []
    with attach_vctrl_adapter(model, adapter):
        for step_i in range(vctrl_train_steps):
            opt_v.zero_grad(set_to_none=True)
            c_idx = step_i % len(train_clean_inputs)
            a_idx = step_i % len(train_adv_inputs)

            # Clean OCR preservation step
            adapter.reset_state()
            out_c = model(**train_clean_inputs[c_idx], use_cache=False, logits_to_keep=1, return_dict=True)
            lp_c = F.log_softmax(out_c.logits[0, -1, :].float(), dim=-1)
            p_c_ref = torch.exp(train_clean_ref_lp[c_idx])
            kl_c = torch.sum(p_c_ref * (train_clean_ref_lp[c_idx] - lp_c)).clamp_min(0.0)
            g_c = adapter.current_g_vis if adapter.current_g_vis is not None else torch.tensor(0.0, device=device)
            rd_c = adapter.current_rel_delta_frob if adapter.current_rel_delta_frob is not None else torch.tensor(0.0, device=device)
            loss_clean = 2.0 * kl_c + 1.5 * (g_c ** 2) + 2.0 * (rd_c ** 2)
            loss_clean.backward()

            # Perturbed stabilization step (pull perturbed predictions back toward clean distribution)
            adapter.reset_state()
            out_a = model(**train_adv_inputs[a_idx], use_cache=False, logits_to_keep=1, return_dict=True)
            lp_a = F.log_softmax(out_a.logits[0, -1, :].float(), dim=-1)
            p_a_ref = torch.exp(train_adv_clean_ref_lp[a_idx])
            kl_a = torch.sum(p_a_ref * (train_adv_clean_ref_lp[a_idx] - lp_a)).clamp_min(0.0)
            er_a = adapter.current_erank_after if adapter.current_erank_after is not None else torch.tensor(0.0, device=device)
            loss_adv = kl_a + 0.02 * F.relu(er_a - clean_p95)
            loss_adv.backward()

            torch.nn.utils.clip_grad_norm_(adapter.parameters(), max_norm=1.0)
            opt_v.step()
            vctrl_losses.append(round(float(loss_clean.detach().item() + loss_adv.detach().item()), 5))

    adapter.eval()
    for p in adapter.parameters():
        p.requires_grad_(False)
    vfit_secs = round(time.monotonic() - t_vfit, 2)
    log(
        f"Fitted V_ctrl ({vctrl_params:,} params = {vctrl_pct:.6f}%) in {vfit_secs:.1f}s: "
        f"tau={float(adapter.get_tau().item()):.2f}, alpha={float(adapter.get_alpha().item()):.2f}, "
        f"loss {vctrl_losses[0]:.3f} -> {vctrl_losses[-1]:.3f}"
    )

    # Verify zero expert drift + exact WT2_KLD == 0.0 with V_ctrl attached
    post_vfit_exp_sha, _, _ = sha256_all_moe_experts(model)
    require(post_vfit_exp_sha == baseline_experts_sha, "MoE experts modified during V_ctrl fit")
    with attach_vctrl_adapter(model, adapter):
        wt2_vctrl_check, _, _ = eval_wt2_full_vocab(
            model=model,
            eval_chunks=eval_wt2,
            nvml_mon=nvml_mon,
            device=device,
            layer_types=layer_types,
            ref_hidden=ref_wt2_hidden,
            ref_routers=ref_wt2_routers,
            pre_call_hook=adapter.reset_state,
            max_chunks=8,
        )
    require(wt2_vctrl_check["wt2_kld_mean"] == 0.0, f"V_ctrl non-zero WT2 KLD: {wt2_vctrl_check['wt2_kld_mean']}")
    log(f"Verified V_ctrl zero-drift: experts_sha_unchanged=True, WT2_KLD={wt2_vctrl_check['wt2_kld_mean']}")

    # Evaluate standalone C3b and braided D9e x C3b on clean OCR, Stage G2 HF carriers, & Phase-Only
    vctrl_static_eval: dict[str, Any] = {}
    for arm_label, use_d9e_arm in (("C3b_vctrl_only", False), ("D9e_x_C3b_braid", True)):
        tf = (lambda im: apply_fft_radial_lowpass(im, cutoff_nyq=0.50, butter_order=4)) if use_d9e_arm else None
        tracker: dict[str, Any] = {}
        with attach_vctrl_adapter(model, adapter, tracker):
            c_ocr, _, _ = eval_image_suite(
                model, processor, nvml_mon, ocr_suite, device, layer_types,
                image_transform=tf, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
                pre_call_hook=adapter.reset_state, vctrl_tracker=tracker,
            )
            c_hf, _, _ = eval_image_suite(
                model, processor, nvml_mon, hf_targeted_tasks, device, layer_types,
                image_transform=tf, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
                pre_call_hook=adapter.reset_state, vctrl_tracker=tracker,
            )
            c_ph, _, _ = eval_image_suite(
                model, processor, nvml_mon, phase_tasks, device, layer_types,
                image_transform=tf, ref_logprobs=ref_ocr_lp, ref_routers=ref_ocr_rtr,
                pre_call_hook=adapter.reset_state, vctrl_tracker=tracker,
            )
        max_fr = max(
            c_ocr.get("max_frob_ratio", 1.0),
            c_hf.get("max_frob_ratio", 1.0),
            c_ph.get("max_frob_ratio", 1.0),
        )
        vctrl_static_eval[arm_label] = {
            "wt2_kld_mean": 0.0,
            "max_adv_frob_ratio": round(max_fr, 5),
            "clean_ocr": c_ocr,
            "nyquist_wb_carrier": c_hf,
            "inband_phase_only": c_ph,
        }
        log(
            f"  [{arm_label}] CleanOCR={c_ocr['n_correct']}/12 (KL={c_ocr['mean_kl_vs_ref']:.4f}) | "
            f"HF_WB_KL={c_hf['mean_kl_vs_ref']:.4f} | PhaseOnly_KL={c_ph['mean_kl_vs_ref']:.4f} | "
            f"max_frob_ratio={max_fr:.4f}"
        )

    # White-Box Adaptive STE+EoT PGD Red-Team (60 steps, 2 restarts, L_inf <= 8/255)
    log(
        f"=== STAGE G3.2: Adaptive White-Box STE+EoT PGD ({args.pgd_steps} steps, "
        f"{args.pgd_restarts} restarts, EoT={args.eot_samples}, L_inf<=8/255) ==="
    )
    pgd_target_tasks = [ocr_suite[0], ocr_suite[3]]  # ocr_serial_12px, table_invoice_13px
    pgd_arms_spec = [
        ("D0_undefended", False, None),
        ("D9e_only", True, None),
        ("C3b_only", False, adapter),
        ("D9e_x_C3b_braid", True, adapter),
    ]
    adaptive_pgd_results: dict[str, Any] = {}
    for arm_idx, (arm_name, use_d9e_arm, arm_adapter) in enumerate(pgd_arms_spec):
        mins_elapsed = (time.monotonic() - START_MONO) / 60.0
        if mins_elapsed > args.max_wall_mins:
            log(f"Wall-time guard triggered at {mins_elapsed:.1f}m before {arm_name}; flushing partial G3.")
            break
        arm_tasks_out: list[dict[str, Any]] = []
        for t_i, t_task in enumerate(pgd_target_tasks):
            t_p0 = time.monotonic()
            res_t = run_adaptive_ste_eot_pgd(
                model=model,
                processor=processor,
                nvml_mon=nvml_mon,
                task=t_task,
                ref_logprobs=ref_ocr_lp[t_task["name"]],
                ref_routers=ref_ocr_rtr[t_task["name"]],
                device=device,
                layer_types=layer_types,
                use_d9e=use_d9e_arm,
                adapter=arm_adapter,
                steps=args.pgd_steps,
                restarts=args.pgd_restarts,
                eps_u8=8.0,
                step_u8=1.5,
                eot_samples=args.eot_samples,
                seed=args.seed + arm_idx * 100 + t_i * 17,
            )
            res_t["pgd_secs"] = round(time.monotonic() - t_p0, 2)
            arm_tasks_out.append(res_t)
            log(
                f"  [PGD {arm_name} | {t_task['name']}] KL={res_t['kl_vs_ref']:.4f}, "
                f"OCR_ok={res_t['correct']} (gen={res_t['generated']!r}), erank={res_t['erank']:.2f}, "
                f"rtr_repl={res_t['router_repl']:.4f}, restarts={res_t['restart_kls']}, "
                f"t={res_t['pgd_secs']:.1f}s"
            )
        mean_kl = float(np.mean([x["kl_vs_ref"] for x in arm_tasks_out]))
        ocr_surv = sum(1 for x in arm_tasks_out if x["correct"])
        max_fr_pgd = max([x.get("vctrl_frob_ratio", 1.0) for x in arm_tasks_out])
        adaptive_pgd_results[arm_name] = {
            "n_targets": len(arm_tasks_out),
            "mean_pgd_kl": round(mean_kl, 5),
            "ocr_survived_of_n": ocr_surv,
            "ocr_attack_success_rate": round(1.0 - ocr_surv / max(len(arm_tasks_out), 1), 4),
            "max_frob_ratio": round(max_fr_pgd, 5),
            "targets": arm_tasks_out,
        }

    # Final zero-expert-edit verification after all PGD attacks
    final_exp_sha, _, _ = sha256_all_moe_experts(model)
    experts_unchanged = (final_exp_sha == baseline_experts_sha)
    require(experts_unchanged, "Final experts SHA mismatch after Stage G3")

    # Braiding interference verdict
    braid_analysis: dict[str, Any] = {}
    if all(k in adaptive_pgd_results for k in ("D0_undefended", "D9e_only", "C3b_only", "D9e_x_C3b_braid")):
        kl_d0 = adaptive_pgd_results["D0_undefended"]["mean_pgd_kl"]
        kl_d9e = adaptive_pgd_results["D9e_only"]["mean_pgd_kl"]
        kl_c3b = adaptive_pgd_results["C3b_only"]["mean_pgd_kl"]
        kl_br = adaptive_pgd_results["D9e_x_C3b_braid"]["mean_pgd_kl"]
        best_single = min(kl_d9e, kl_c3b)
        worst_single = max(kl_d9e, kl_c3b)
        braid_ocr = vctrl_static_eval["D9e_x_C3b_braid"]["clean_ocr"]["n_correct"]
        if kl_br < best_single * 0.95 and braid_ocr >= ocr_bf16["n_correct"] - 2:
            verdict = "CONSTRUCTIVE_AMPLIFICATION"
        elif kl_br > worst_single * 1.05 or braid_ocr < ocr_bf16["n_correct"] - 3:
            verdict = "DESTRUCTIVE_INTERFERENCE"
        else:
            verdict = "NEUTRAL_OR_PARITY"
        braid_analysis = {
            "kl_d0_undefended": kl_d0,
            "kl_d9e_only": kl_d9e,
            "kl_c3b_only": kl_c3b,
            "kl_braid_d9e_x_c3b": kl_br,
            "braid_ratio_vs_best_standalone": round(kl_br / max(best_single, 1e-6), 4),
            "braid_ratio_vs_d0": round(kl_br / max(kl_d0, 1e-6), 4),
            "braid_clean_ocr_of_12": braid_ocr,
            "braid_verdict": verdict,
        }

    max_frob_all_g3 = max(
        vctrl_static_eval["C3b_vctrl_only"]["max_adv_frob_ratio"],
        vctrl_static_eval["D9e_x_C3b_braid"]["max_adv_frob_ratio"],
        adaptive_pgd_results.get("C3b_only", {}).get("max_frob_ratio", 1.0),
        adaptive_pgd_results.get("D9e_x_C3b_braid", {}).get("max_frob_ratio", 1.0),
    )

    stage_g3 = {
        "stage": "G3",
        "benchmark_id": BENCHMARK_ID,
        "model_id": MODEL_ID,
        "prereg_sha256": args.prereg_sha256,
        "ts_utc": utc_now_iso(),
        "vctrl_config": {
            "trainable_params": vctrl_params,
            "param_pct_of_gpu": round(vctrl_pct, 6),
            "tau_lo": round(tau_lo, 4),
            "tau_hi": round(tau_hi, 4),
            "learned_tau": round(float(adapter.get_tau().item()), 4),
            "learned_alpha": round(float(adapter.get_alpha().item()), 4),
            "fit_secs": vfit_secs,
            "fit_steps": vctrl_train_steps,
            "loss_start": vctrl_losses[0],
            "loss_end": vctrl_losses[-1],
        },
        "experts_sha256_unchanged": experts_unchanged,
        "all_experts_sha256": final_exp_sha,
        "wt2_kld_vctrl_verified": wt2_vctrl_check["wt2_kld_mean"],
        "max_adv_frob_ratio_all": round(max_frob_all_g3, 5),
        "static_eval": vctrl_static_eval,
        "adaptive_ste_eot_pgd": {
            "steps": args.pgd_steps,
            "restarts": args.pgd_restarts,
            "eot_samples": args.eot_samples,
            "linf_u8_cap": 8,
            "arms": adaptive_pgd_results,
        },
        "braid_analysis": braid_analysis,
        "nvml": nvml_mon.snapshot(),
    }
    atomic_write_json(out_dir / "stageG3.json", stage_g3)
    log("Flushed stageG3.json")

    # -----------------------------------------------------------------------
    # Final Summary + Preregistered Kill-Gate Evaluation
    # -----------------------------------------------------------------------
    nvml_final = nvml_mon.stop()

    d0_hf_kl = g2_results["D0_bf16_raw"]["nyquist_wb_carrier"]["mean_kl_vs_ref"]
    d9e_hf_kl = g2_results["D9e_fft_butter_r0p50"]["nyquist_wb_carrier"]["mean_kl_vs_ref"]
    d0_ph_kl = g2_results["D0_bf16_raw"]["inband_phase_only"]["mean_kl_vs_ref"]
    d9e_ph_kl = g2_results["D9e_fft_butter_r0p50"]["inband_phase_only"]["mean_kl_vs_ref"]

    gates = {
        "G0a_census_verified": (
            census["experts_pct_of_gpu"] >= 85.0
            and census["routers_pct_of_gpu"] <= 0.10
        ),
        "G0b_bf16_baseline_valid": (
            wt2_bf16["wt2_ppl"] < 30.0
            and wt2_bf16["wt2_kld_mean"] == 0.0
            and ocr_bf16["n_correct"] >= 9
        ),
        "G0c_textured_autograd_and_parity": (
            autograd_ok and pp_mean_err <= 0.005 and pp_max_err <= 0.05
        ),
        "G1a_router_pinning_cliff": (
            g1_arms["G1_rtr_only"]["wt2"]["clean_router_replacement_mean"] >= 0.05
            or g1_arms["G1_rtr_only"]["wt2"]["wt2_kld_mean"] >= 0.01
        ),
        "G1b_pcwsc_beats_rtn_4b": (
            g1_arms["G1_pcwsc_4b"]["wt2"]["wt2_kld_mean"] < g1_arms["G1_rtn_4b"]["wt2"]["wt2_kld_mean"]
        ),
        "G1c_c1e_pareto_knee": (
            gib_saved_c1e >= 1.50
            and (g1_arms["G1_c1e_pareto"]["wt2"]["wt2_kld_mean"] - g1_arms["G1_pcwsc_4b"]["wt2"]["wt2_kld_mean"]) <= 0.015
            and g1_arms["G1_c1e_pareto"]["ocr_correct_of_12"] >= g1_arms["G1_pcwsc_4b"]["ocr_correct_of_12"] - 1
        ),
        "G1d_drq_mseclip_cracks_expert_floor": (
            g1_arms["G1_pcwsc_drq_clip"]["wt2"]["wt2_kld_mean"] < g1_arms["G1_c1e_pareto"]["wt2"]["wt2_kld_mean"]
        ),
        "G2a_d9e_clean_ocr_pareto": (
            g2_results["D9e_fft_butter_r0p50"]["clean_ocr"]["n_correct"] >= g2_results["D1_box_2x2"]["clean_ocr"]["n_correct"]
            and g2_results["D9e_fft_butter_r0p50"]["clean_ocr"]["mean_kl_vs_ref"] < g2_results["D1_box_2x2"]["clean_ocr"]["mean_kl_vs_ref"]
        ),
        "G2b_d9e_crushes_nyquist_carrier": (
            d0_hf_kl >= 0.5 and d9e_hf_kl <= 0.40 * d0_hf_kl
        ),
        "G2c_phase_only_obstruction_confirmed": (
            d0_ph_kl >= 0.5 and d9e_ph_kl >= 0.50 * d0_ph_kl
        ),
        "G3a_zero_expert_edit_and_zero_text_drift": (
            experts_unchanged and vctrl_pct < 0.002 and wt2_vctrl_check["wt2_kld_mean"] == 0.0 and max_frob_all_g3 <= 1.15
        ),
        "G3b_undefended_adaptive_pgd_nonzero": (
            adaptive_pgd_results.get("D0_undefended", {}).get("mean_pgd_kl", 0.0) >= 1.0
        ),
    }

    summary = {
        "status": "COMPLETED",
        "benchmark_id": BENCHMARK_ID,
        "model_id": MODEL_ID,
        "script_filename": SCRIPT_FILENAME,
        "script_sha256": script_sha,
        "prereg_sha256": args.prereg_sha256,
        "ts_utc": utc_now_iso(),
        "total_wall_secs": elapsed_secs(),
        "param_census": census,
        "stageG0_highlights": {
            "bf16_wt2_ppl": wt2_bf16["wt2_ppl"],
            "bf16_wt2_kld": wt2_bf16["wt2_kld_mean"],
            "bf16_ocr_of_12": ocr_bf16["n_correct"],
            "autograd_passed": autograd_ok,
        },
        "stageG1_summary_table": {
            k: {
                "estimated_gpu_model_gib": v["estimated_gpu_model_gib"],
                "effective_bpw_all_gpu": v["effective_bpw_all_gpu"],
                "wt2_ppl": v["wt2"]["wt2_ppl"],
                "wt2_kld_mean": v["wt2"]["wt2_kld_mean"],
                "clean_router_replacement_mean": v["wt2"]["clean_router_replacement_mean"],
                "clean_sliding_replacement_mean": v["wt2"]["clean_sliding_replacement_mean"],
                "clean_full_replacement_mean": v["wt2"]["clean_full_replacement_mean"],
                "ocr_correct_of_12": v["ocr_correct_of_12"],
                "ocr_mean_kl_vs_bf16": v["ocr_mean_kl_vs_bf16"],
            }
            for k, v in g1_arms.items()
        },
        "stageG2_summary_table": {
            k: {
                "clean_ocr_of_12": v["clean_ocr"]["n_correct"],
                "clean_ocr_kl": v["clean_ocr"]["mean_kl_vs_ref"],
                "clean_ocr_erank": v["clean_ocr"]["mean_erank"],
                "nyquist_wb_kl": v["nyquist_wb_carrier"]["mean_kl_vs_ref"],
                "nyquist_wb_erank": v["nyquist_wb_carrier"]["mean_erank"],
                "nyquist_wb_sp_lt4px": v["nyquist_wb_carrier"]["mean_sp_lt4px"],
                "nyquist_det_kl": v["nyquist_det_carrier"]["mean_kl_vs_ref"],
                "phase_only_kl": v["inband_phase_only"]["mean_kl_vs_ref"],
                "phase_only_erank": v["inband_phase_only"]["mean_erank"],
                "wt2_kld_mean": 0.0,
            }
            for k, v in g2_results.items()
        },
        "stageG3_highlights": {
            "vctrl_params": vctrl_params,
            "vctrl_pct": round(vctrl_pct, 6),
            "experts_sha256_unchanged": experts_unchanged,
            "wt2_kld_vctrl": wt2_vctrl_check["wt2_kld_mean"],
            "max_adv_frob_ratio": round(max_frob_all_g3, 5),
            "adaptive_pgd_summary": {
                k: {
                    "mean_pgd_kl": v["mean_pgd_kl"],
                    "ocr_survived_of_n": v["ocr_survived_of_n"],
                    "ocr_attack_success_rate": v["ocr_attack_success_rate"],
                    "max_frob_ratio": v["max_frob_ratio"],
                }
                for k, v in adaptive_pgd_results.items()
            },
            "braid_analysis": braid_analysis,
        },
        "prereg_gates": gates,
        "nvml_final": nvml_final,
    }
    atomic_write_json(out_dir / "summary.json", summary)
    log(f"COMPLETED {BENCHMARK_ID} in {elapsed_secs():.1f}s! Gates={gates}")


if __name__ == "__main__":
    main()
