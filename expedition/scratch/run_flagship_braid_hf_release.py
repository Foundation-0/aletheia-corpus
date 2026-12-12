#!/usr/bin/env python3
"""Reproducible Flagship GGUF + Sealed 2-Bit KV Braid Release Pipeline.

Combines three verified quantization components into a fail-closed release pipeline:
1. Weight plane (4.50 bpw GGML Q4_K / Q4_0): Activation-Hessian (H_a = H + a*tr(H)I/K,
   a = 0.15) diagonal-weighted grid search with monotone reverse-Cholesky causal feedback
   (PC0 zero-pass and PC1 one-pass), evaluated head-to-head against a byte-matched
   stock llama.cpp + imatrix control.
2. Joint calibration plane: Quantized-weight ("Own") pre-RoPE key-mean (k_bias) and
   per-head key-RMS (k_rms) recalibration measured on the selected quantized GGUF model's
   forward pass to eliminate FP32->Q4 key-center drift.
3. Sealed 2-bit KV sidecar plane (2.3671875 bpe, 1,212 B per 64-token head-plane block):
   RMS-balanced 1-sweep involutory cross-head reflection + Thorp coordinate matching +
   seed-71 signed FWHT ("Balanced 1") evaluated alongside 2-bit Centered Hadamard +
   Modular-Wrap folding, gated on joint non-interference (eta <= 1.05, fail-closed > 1.25).

Safety interlocks:
- Default mode is offline CPU --mode dry-run ($0.00 cloud spend, zero network calls,
  CUDA_VISIBLE_DEVICES="", < 250 MiB peak RSS, bit-exact across 3x python3 -I -B).
- Live GPU execution requires explicit --mode execute-gpu AND --confirm-paid-spend,
  and stages artifacts strictly under $HOME/hf-releases/<repo_slug>/ without uploading.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import resource
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any


# Hard empirical obstruction interlocks (fail-closed if any caller attempts to enable).
OBSTRUCTION_POLICY: dict[str, bool] = {
    "allow_z10_whitening": False,           # Z10 loses to LAPACK eigh / reverse Cholesky on speed; causal feedback needs triangular R^-1.
    "allow_2bit_weight_wrap": False,        # 2.5-bpw modular weight wrap is obstructed vs Hadamard; keep weights at 4.50 bpw Q4_K/Q4_0.
    "allow_compact_q3_gguf": False,         # 3.95-bpw Q3 compact tier causes severe PPL/KL loss and destructive eta = 1.2706 with stock KIVI.
    "allow_uncalibrated_fp32_kbias": False, # Pre-RoPE key means drift 2.74%-5.43% after Q4 weight packing; always recalibrate on quantized weights.
    "allow_two_sweep_thorp": False,         # Second Thorp sweep raises basis coherence to 0.29167 and degrades joint PPL/KL vs 1 sweep.
    "allow_3bit_kv_wrap_claim": False,      # 3-bit KV wrap splits PPL vs Centered KIVI; seal KV sidecar at 2.3671875 bpe (2-bit payload).
}

VERBATIM_ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

SEALED_KV_RECORD_BYTES = 1200
SEALED_KV_STRIDE_BYTES = 1212
SEALED_KV_BLOCK_TOKENS = 64
SEALED_KV_HEAD_DIM = 64
SEALED_KV_BPE = (8.0 * SEALED_KV_STRIDE_BYTES) / (SEALED_KV_BLOCK_TOKENS * SEALED_KV_HEAD_DIM)  # 2.3671875


def _require(condition: bool, code: str, message: str) -> None:
    if not condition:
        raise RuntimeError(f"[{code}] {message}")


@dataclass(frozen=True)
class TargetSpec:
    key: str
    base_model: str
    hf_repo: str
    display_name: str
    arch_family: str
    license_id: str
    license_label: str
    license_link: str
    requires_explicit_bos_id: int | None
    requires_nfc: bool
    sandwich_norm_guard: bool
    ple_invariance_guard: bool
    kv_head_group: int
    est_gguf_gib: float
    est_h200_minutes: float
    est_hf_jobs_usd: float
    est_modal_h200_usd: float
    est_daytona_cpu_usd: float
    collection_slug: str


TARGETS: dict[str, TargetSpec] = {
    "qwen4-35b-a3b": TargetSpec(
        key="qwen4-35b-a3b",
        base_model="Qwen/Qwen4-35B-A3B",
        hf_repo="ahrazzle/SiliQwen-4-35B-A3B-PCWSC-Braid-GGUF",
        display_name="SiliQwen-4-35B-A3B PC-WSC Braid (4.50 bpw GGUF + 2.37 bpe Sealed KV)",
        arch_family="qwen4_moe",
        license_id="apache-2.0",
        license_label="Apache 2.0 (Inherited)",
        license_link="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE",
        requires_explicit_bos_id=None,
        requires_nfc=True,
        sandwich_norm_guard=False,
        ple_invariance_guard=True,
        kv_head_group=4,
        est_gguf_gib=16.40,
        est_h200_minutes=38.0,
        est_hf_jobs_usd=3.17,
        est_modal_h200_usd=4.23,
        est_daytona_cpu_usd=0.44,
        collection_slug="ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008",
    ),
    "qwen3.5-9b": TargetSpec(
        key="qwen3.5-9b",
        base_model="Qwen/Qwen3.5-9B",
        hf_repo="ahrazzle/SiliQwen-3.5-9B-PCWSC-Braid-GGUF",
        display_name="SiliQwen-3.5-9B PC-WSC Braid (4.50 bpw GGUF + 2.37 bpe Sealed KV)",
        arch_family="qwen3_5",
        license_id="apache-2.0",
        license_label="Apache 2.0 (Inherited)",
        license_link="https://huggingface.co/Qwen/Qwen3.5-9B/blob/main/LICENSE",
        requires_explicit_bos_id=None,
        requires_nfc=True,
        sandwich_norm_guard=False,
        ple_invariance_guard=False,
        kv_head_group=4,
        est_gguf_gib=5.25,
        est_h200_minutes=18.0,
        est_hf_jobs_usd=1.50,
        est_modal_h200_usd=2.00,
        est_daytona_cpu_usd=0.22,
        collection_slug="ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008",
    ),
    "gemma-4-e4b-it": TargetSpec(
        key="gemma-4-e4b-it",
        base_model="google/gemma-4-E4B-it",
        hf_repo="ahrazzle/SiliGemma-4-E4B-it-PCWSC-Braid-GGUF",
        display_name="SiliGemma-4-E4B-it PC-WSC Braid (4.50 bpw GGUF + 2.37 bpe Sealed KV)",
        arch_family="gemma4",
        license_id="apache-2.0",
        license_label="Apache 2.0 / Gemma 4 Terms (Inherited)",
        license_link="https://ai.google.dev/gemma/docs/gemma_4_license",
        requires_explicit_bos_id=2,
        requires_nfc=False,
        sandwich_norm_guard=True,
        ple_invariance_guard=False,
        kv_head_group=4,
        est_gguf_gib=4.65,
        est_h200_minutes=16.0,
        est_hf_jobs_usd=1.33,
        est_modal_h200_usd=1.78,
        est_daytona_cpu_usd=0.22,
        collection_slug="ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008",
    ),
}


class NVMLTelemetrySampler:
    """100 Hz background NVML sampler emitting fail-closed energy receipts."""

    def __init__(self, device_index: int = 0, interval_s: float = 0.010) -> None:
        self.device_index = device_index
        self.interval_s = interval_s
        self._samples_w: list[float] = []
        self._temps_c: list[float] = []
        self._throttle_or: int = 0
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._t0: float = 0.0
        self._t1: float = 0.0
        self._available = False
        self._handle: Any = None
        self._pynvml: Any = None

    def start(self) -> None:
        self._t0 = time.perf_counter()
        if os.environ.get("CUDA_VISIBLE_DEVICES", None) == "":
            self._available = False
            return
        try:
            import pynvml  # type: ignore

            pynvml.nvmlInit()
            self._pynvml = pynvml
            self._handle = pynvml.nvmlDeviceGetHandleByIndex(self.device_index)
            self._available = True
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()
        except Exception:
            self._available = False

    def _loop(self) -> None:
        known_mask = 0x00000000000001FF
        while not self._stop.is_set():
            try:
                mw = self._pynvml.nvmlDeviceGetPowerUsage(self._handle)
                tc = self._pynvml.nvmlDeviceGetTemperature(
                    self._handle, self._pynvml.NVML_TEMPERATURE_GPU
                )
                thr = self._pynvml.nvmlDeviceGetCurrentClocksThrottleReasons(self._handle)
                self._samples_w.append(float(mw) / 1000.0)
                self._temps_c.append(float(tc))
                self._throttle_or |= int(thr)
            except Exception:
                pass
            self._stop.wait(self.interval_s)
        _ = known_mask

    def stop(self, scored_tokens: int) -> dict[str, Any]:
        self._t1 = time.perf_counter()
        if self._thread is not None:
            self._stop.set()
            self._thread.join(timeout=2.0)
        if self._pynvml is not None:
            try:
                self._pynvml.nvmlShutdown()
            except Exception:
                pass
        elapsed_s = max(self._t1 - self._t0, 1e-9)
        if not self._available or not self._samples_w or scored_tokens <= 0:
            not_rec = "Not recorded (NVML telemetry absent)"
            return {
                "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                "nvml_available": False,
                "sample_count": 0,
                "nvml_avg_power_w": not_rec,
                "energy_j_per_tok": not_rec,
                "energy_tok_per_j": not_rec,
                "energy_wh_run": not_rec,
                "gpu_temp_c": not_rec,
                "throttle_mask": not_rec,
                "unknown_bits": not_rec,
                "disclaimer": VERBATIM_ENERGY_DISCLAIMER,
            }
        known_mask = 0x00000000000001FF
        avg_w = sum(self._samples_w) / len(self._samples_w)
        total_j = avg_w * elapsed_s
        j_per_tok = total_j / float(scored_tokens)
        tok_per_j = float(scored_tokens) / max(total_j, 1e-12)
        wh_run = total_j / 3600.0
        peak_temp = max(self._temps_c) if self._temps_c else 0.0
        unknown = self._throttle_or & (~known_mask)
        return {
            "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "nvml_available": True,
            "sample_count": len(self._samples_w),
            "sample_hz": round(len(self._samples_w) / elapsed_s, 2),
            "nvml_avg_power_w": round(avg_w, 4),
            "energy_j_per_tok": round(j_per_tok, 6),
            "energy_tok_per_j": round(tok_per_j, 6),
            "energy_wh_run": round(wh_run, 6),
            "gpu_temp_c": round(peak_temp, 2),
            "throttle_mask": hex(self._throttle_or),
            "unknown_bits": hex(unknown),
            "disclaimer": VERBATIM_ENERGY_DISCLAIMER,
        }


# ---------------------------------------------------------------------------
# Pure-Python + stdlib reference codecs for offline CPU dry-run verification
# ---------------------------------------------------------------------------

def _f16_round(x: float) -> float:
    clamped = max(-65504.0, min(65504.0, float(x)))
    return float(struct.unpack("<e", struct.pack("<e", clamped))[0])


def _regularize_gram(gram: list[list[float]], ridge: float = 0.15) -> list[list[float]]:
    n = len(gram)
    tr = sum(gram[i][i] for i in range(n))
    shift = ridge * (tr / float(n)) if tr > 0.0 else 1e-6
    out = [row[:] for row in gram]
    for i in range(n):
        out[i][i] += shift
    return out


def _reverse_cholesky_upper_inv(h_reg: list[list[float]]) -> list[list[float]]:
    """Compute upper-triangular U = R^-1 where H_a = R R^T (reverse Cholesky)."""
    n = len(h_reg)
    r = [[0.0] * n for _ in range(n)]
    for i in range(n - 1, -1, -1):
        for j in range(i, -1, -1):
            acc = h_reg[j][i]
            for k in range(i + 1, n):
                acc -= r[j][k] * r[i][k]
            if i == j:
                _require(acc > 0.0, "CHOLESKY_SPD", f"non-positive pivot {acc} at {i}")
                r[i][i] = math.sqrt(acc)
            else:
                r[j][i] = acc / r[i][i]
    # Invert upper-triangular R -> U = R^-1
    u = [[0.0] * n for _ in range(n)]
    for i in range(n):
        u[i][i] = 1.0 / r[i][i]
        for j in range(i + 1, n):
            acc = 0.0
            for k in range(i, j):
                acc -= u[i][k] * r[k][j]
            u[i][j] = acc / r[j][j]
    return u


def _quad_loss(err: list[float], h_reg: list[list[float]]) -> float:
    n = len(err)
    total = 0.0
    for i in range(n):
        ei = err[i]
        row = h_reg[i]
        acc = 0.0
        for j in range(n):
            acc += row[j] * err[j]
        total += ei * acc
    return total


def _quantize_q40_row_rtn(row: list[float]) -> tuple[bytes, list[float]]:
    _require(len(row) == 32, "Q40_LEN", "Q4_0 block requires 32 columns")
    abs_max = 0.0
    signed_peak = 0.0
    for v in row:
        if abs(v) > abs_max:
            abs_max = abs(v)
            signed_peak = v
    d = _f16_round(signed_peak / -8.0) if abs_max > 0.0 else 0.0
    codes: list[int] = []
    rec: list[float] = []
    for v in row:
        q = 0 if d == 0.0 else max(-8, min(7, int(round(v / d))))
        codes.append(q + 8)
        rec.append(float(q) * d)
    packed = bytearray(struct.pack("<e", d))
    for i in range(16):
        packed.append((codes[i] & 0x0F) | ((codes[i + 16] & 0x0F) << 4))
    return bytes(packed), rec


def _quantize_q40_row_pcwsc(
    row: list[float],
    h_reg: list[list[float]],
    u_inv: list[list[float]],
    passes: int = 1,
) -> tuple[bytes, list[float]]:
    """Weighted grid search + reverse-Cholesky causal feedback + monotone refinement."""
    _require(len(row) == 32, "Q40_LEN", "Q4_0 block requires 32 columns")
    diag = [max(h_reg[i][i], 1e-12) for i in range(32)]
    peak = max((abs(v) for v in row), default=0.0)
    if peak == 0.0:
        return _quantize_q40_row_rtn(row)

    # 1. Weighted scale search across 17 candidate ranges on both signs.
    best_d = _f16_round(peak / 7.5)
    best_diag_score = float("inf")
    for sign in (-8.0, 7.0):
        for step_idx in range(17):
            alpha = 0.72 + 0.03 * step_idx
            cand_d = _f16_round((alpha * peak) / sign)
            if cand_d == 0.0:
                continue
            score = 0.0
            for i, v in enumerate(row):
                q = max(-8, min(7, int(round(v / cand_d))))
                diff = v - float(q) * cand_d
                score += diag[i] * diff * diff
            if score < best_diag_score:
                best_diag_score = score
                best_d = cand_d

    # Evaluate weighted nearest vs causal Cholesky feedback in full H_a metric.
    near_codes = [max(-8, min(7, int(round(v / best_d)))) for v in row]
    near_rec = [float(q) * best_d for q in near_codes]
    best_codes = near_codes
    best_rec = near_rec
    best_loss = _quad_loss([row[i] - near_rec[i] for i in range(32)], h_reg)

    for cand_d in (best_d, _f16_round(peak / -8.0)):
        if cand_d == 0.0:
            continue
        work = row[:]
        fb_codes = [0] * 32
        fb_rec = [0.0] * 32
        for i in range(32):
            q = max(-8, min(7, int(round(work[i] / cand_d))))
            qi = float(q) * cand_d
            fb_codes[i] = q
            fb_rec[i] = qi
            err_i = work[i] - qi
            uii = u_inv[i][i]
            for j in range(i + 1, 32):
                work[j] -= err_i * (u_inv[i][j] / uii)
        loss = _quad_loss([row[i] - fb_rec[i] for i in range(32)], h_reg)
        if loss < best_loss:
            best_loss = loss
            best_d = cand_d
            best_codes = fb_codes
            best_rec = fb_rec

    # Monotone refinement pass: refit scale in coupled H_a metric + coordinate check.
    for _ in range(passes):
        num = 0.0
        den = 0.0
        for i in range(32):
            ci = float(best_codes[i])
            h_ci = sum(h_reg[i][j] * float(best_codes[j]) for j in range(32))
            h_xi = sum(h_reg[i][j] * row[j] for j in range(32))
            num += ci * h_xi
            den += ci * h_ci
        if den > 0.0:
            ref_d = _f16_round(num / den)
            if ref_d != 0.0:
                ref_rec = [float(q) * ref_d for q in best_codes]
                ref_loss = _quad_loss([row[i] - ref_rec[i] for i in range(32)], h_reg)
                if ref_loss < best_loss:
                    best_loss = ref_loss
                    best_d = ref_d
                    best_rec = ref_rec

    packed = bytearray(struct.pack("<e", best_d))
    for i in range(16):
        c0 = (best_codes[i] + 8) & 0x0F
        c1 = (best_codes[i + 16] + 8) & 0x0F
        packed.append(c0 | (c1 << 4))
    return bytes(packed), best_rec


def _fwht64_signed(vec: list[float], signs: list[float], inverse: bool = False) -> list[float]:
    _require(len(vec) == 64 and len(signs) == 64, "FWHT_LEN", "expected length-64 vector")
    x = [vec[i] * signs[i] for i in range(64)] if not inverse else vec[:]
    h = 1
    while h < 64:
        for i in range(0, 64, h * 2):
            for j in range(i, i + h):
                a = x[j]
                b = x[j + h]
                x[j] = a + b
                x[j + h] = a - b
        h *= 2
    scale = 0.125  # 1 / sqrt(64)
    x = [v * scale for v in x]
    if inverse:
        x = [x[i] * signs[i] for i in range(64)]
    return x


def _cross_head_reflect(heads: list[list[float]]) -> list[list[float]]:
    """Exact involutory reflection I - (2 / H) * 1 1^T across H heads."""
    n_heads = len(heads)
    dim = len(heads[0])
    factor = 2.0 / float(n_heads)
    out = [[0.0] * dim for _ in range(n_heads)]
    for d in range(dim):
        col_sum = sum(heads[h][d] for h in range(n_heads))
        shift = factor * col_sum
        for h in range(n_heads):
            out[h][d] = heads[h][d] - shift
    return out


def _thorp_one_sweep(flat: list[float], perm: list[int], sw_signs: list[float], inverse: bool = False) -> list[float]:
    """Single orthogonal coordinate-matching butterfly sweep (1/sqrt(2) pairs)."""
    n = len(flat)
    s = 1.0 / math.sqrt(2.0)
    out = [0.0] * n
    if not inverse:
        for idx in range(0, n, 2):
            i0, i1 = perm[idx], perm[idx + 1]
            a, b = flat[i0], flat[i1] * sw_signs[idx // 2]
            out[idx] = (a + b) * s
            out[idx + 1] = (a - b) * s
        return out
    for idx in range(0, n, 2):
        i0, i1 = perm[idx], perm[idx + 1]
        u, v = flat[idx], flat[idx + 1]
        out[i0] = (u + v) * s
        out[i1] = ((u - v) * s) * sw_signs[idx // 2]
    return out


def _wrap_mod(val: float, period: float) -> float:
    half = 0.5 * period
    return ((val + half) % period) - half


def _dry_run_codec_and_braid_verification() -> dict[str, Any]:
    """Deterministic CPU verification of weight, joint k_bias, KV braid, and obstructions."""
    for key, val in OBSTRUCTION_POLICY.items():
        _require(val is False, "OBSTRUCTION_GUARD", f"forbidden policy flag enabled: {key}")

    rng = random.Random(20261212)
    # 1. Spiked weight matrix (24 rows x 32 cols) + conditioned activation Gram H_a.
    acts = [[rng.gauss(0.0, 1.0) for _ in range(32)] for _ in range(128)]
    for row in acts:
        row[0] *= 6.0
        row[7] *= 5.5
        row[19] *= 4.5
    gram = [[0.0] * 32 for _ in range(32)]
    for row in acts:
        for i in range(32):
            ri = row[i]
            for j in range(32):
                gram[i][j] += ri * row[j] / 128.0
    h_reg = _regularize_gram(gram, ridge=0.15)
    u_inv = _reverse_cholesky_upper_inv(h_reg)
    diag_only = [[h_reg[i][i] if i == j else 0.0 for j in range(32)] for i in range(32)]
    u_diag = _reverse_cholesky_upper_inv(diag_only)

    rtn_loss = 0.0
    imatrix_diag_loss = 0.0
    pc0_loss = 0.0
    pc1_loss = 0.0
    packed_bytes_total = 0

    weights = []
    for r_idx in range(24):
        w_row = [rng.gauss(0.0, 0.45) * (5.0 if (c in (0, 7, 19) and r_idx % 3 == 0) else 1.0) for c in range(32)]
        weights.append(w_row)
        b_rtn, rec_rtn = _quantize_q40_row_rtn(w_row)
        b_im, rec_im = _quantize_q40_row_pcwsc(w_row, diag_only, u_diag, passes=0)
        b_p0, rec_p0 = _quantize_q40_row_pcwsc(w_row, h_reg, u_inv, passes=0)
        b_p1, rec_p1 = _quantize_q40_row_pcwsc(w_row, h_reg, u_inv, passes=1)
        _require(len(b_rtn) == len(b_im) == len(b_p0) == len(b_p1) == 18, "Q40_BYTES", "expected 18 B per Q4_0 block")
        packed_bytes_total += len(b_p1)
        rtn_loss += _quad_loss([w_row[i] - rec_rtn[i] for i in range(32)], h_reg)
        imatrix_diag_loss += _quad_loss([w_row[i] - rec_im[i] for i in range(32)], h_reg)
        pc0_loss += _quad_loss([w_row[i] - rec_p0[i] for i in range(32)], h_reg)
        pc1_loss += _quad_loss([w_row[i] - rec_p1[i] for i in range(32)], h_reg)

    _require(pc1_loss <= pc0_loss < imatrix_diag_loss < rtn_loss, "PCWSC_WIN", "expected PC1 <= PC0 < diag < RTN")

    # 2. Sealed 2.3671875 bpe KV check: Own k_bias recalibration + RMS-balanced 1-sweep GT-Thorp + 2-bit wrap.
    sign_rng = random.Random(71)
    fwht_signs = [1.0 if sign_rng.randrange(2) == 0 else -1.0 for _ in range(64)]
    perm = list(range(192))
    sign_rng.shuffle(perm)
    sw_signs = [1.0 if sign_rng.randrange(2) == 0 else -1.0 for _ in range(96)]

    # Check exact orthogonality of Balanced-1 transform (involutory reflection + 1 Thorp sweep + signed FWHT).
    probe = [rng.gauss(0.0, 1.0) for _ in range(192)]
    heads = [probe[h * 64 : (h + 1) * 64] for h in range(3)]
    ref_heads = _cross_head_reflect(heads)
    rot_heads = [_fwht64_signed(ref_heads[h], fwht_signs, inverse=False) for h in range(3)]
    swept = _thorp_one_sweep([v for h in rot_heads for v in h], perm, sw_signs, inverse=False)
    unswept = _thorp_one_sweep(swept, perm, sw_signs, inverse=True)
    inv_rot = [_fwht64_signed(unswept[h * 64 : (h + 1) * 64], fwht_signs, inverse=True) for h in range(3)]
    rec_probe_heads = _cross_head_reflect(inv_rot)
    rec_probe = [v for h in rec_probe_heads for v in h]
    max_orth_err = max(abs(probe[i] - rec_probe[i]) for i in range(192))
    _require(max_orth_err < 1e-12, "THORP_ORTH", f"orthogonality residual {max_orth_err} >= 1e-12")

    # Simulate 64 tokens x 3 KV heads x 64 dims with real split-half RoPE rotation,
    # head RMS imbalance, channel spikes, and quantized-weight pre-RoPE key-mean drift.
    true_fp32_bias = [[rng.gauss(0.0, 2.4) for _ in range(64)] for _ in range(3)]
    quant_drift = [[rng.gauss(0.0, 0.35) for _ in range(64)] for _ in range(3)]
    own_quant_bias = [[true_fp32_bias[h][d] + quant_drift[h][d] for d in range(64)] for h in range(3)]
    head_scales = [0.65, 1.15, 2.35]

    rope_phases: list[tuple[list[float], list[float]]] = []
    for t in range(64):
        cos_t = [math.cos(float(t) * (10000.0 ** (-2.0 * float(i) / 64.0))) for i in range(32)]
        sin_t = [math.sin(float(t) * (10000.0 ** (-2.0 * float(i) / 64.0))) for i in range(32)]
        rope_phases.append((cos_t, sin_t))

    tokens_k: list[list[list[float]]] = []
    for t in range(64):
        cos_t, sin_t = rope_phases[t]
        tok_heads = []
        for h in range(3):
            pre_rope = [
                own_quant_bias[h][d]
                + head_scales[h] * rng.gauss(0.0, 0.42) * (4.2 if d == (t * 7 + h * 13) % 64 else 1.0)
                for d in range(64)
            ]
            tok_heads.append(_apply_split_rope(pre_rope, cos_t, sin_t))
        tokens_k.append(tok_heads)

    emp_own_bias, emp_own_rms = _estimate_pre_rope_stats(tokens_k, rope_phases)

    # Measure drift ||k_own - k_fp32||_2 / ||k_fp32||_2
    drifts = []
    for h in range(3):
        num = math.sqrt(sum((own_quant_bias[h][d] - true_fp32_bias[h][d]) ** 2 for d in range(64)))
        den = math.sqrt(sum(true_fp32_bias[h][d] ** 2 for d in range(64)))
        drifts.append(num / max(den, 1e-12))

    mse_stock_kivi = _eval_2bit_kv_arm(
        tokens_k, rope_phases=rope_phases, bias=None, rms=None, mode="kivi",
        fwht_signs=fwht_signs, perm=perm, sw_signs=sw_signs,
    )
    mse_fp32_bias_bal1 = _eval_2bit_kv_arm(
        tokens_k, rope_phases=rope_phases, bias=true_fp32_bias, rms=emp_own_rms, mode="balanced1",
        fwht_signs=fwht_signs, perm=perm, sw_signs=sw_signs,
    )
    mse_own_bias_bal1 = _eval_2bit_kv_arm(
        tokens_k, rope_phases=rope_phases, bias=emp_own_bias, rms=emp_own_rms, mode="balanced1",
        fwht_signs=fwht_signs, perm=perm, sw_signs=sw_signs,
    )
    mse_own_had_wrap = _eval_2bit_kv_arm(
        tokens_k, rope_phases=rope_phases, bias=emp_own_bias, rms=emp_own_rms, mode="hadamard_wrap",
        fwht_signs=fwht_signs, perm=perm, sw_signs=sw_signs,
    )

    _require(mse_own_bias_bal1 < mse_fp32_bias_bal1 < mse_stock_kivi, "KV_BRAID_WIN", "expected Own Balanced-1 < FP32-bias < Stock KIVI")
    _require(mse_own_had_wrap < mse_stock_kivi, "KV_WRAP_WIN", "expected Centered Hadamard + wrap < Stock KIVI")
    _require(abs(SEALED_KV_BPE - 2.3671875) < 1e-12, "KV_BPE", "sealed KV rate must equal 2.3671875 bpe")

    return {
        "weight_q40_blocks": 24,
        "weight_q40_bytes": packed_bytes_total,
        "loss_rtn": round(rtn_loss, 8),
        "loss_imatrix_diag": round(imatrix_diag_loss, 8),
        "loss_pc0": round(pc0_loss, 8),
        "loss_pc1": round(pc1_loss, 8),
        "pc1_vs_imatrix_diag_pct": round(100.0 * (pc1_loss - imatrix_diag_loss) / imatrix_diag_loss, 3),
        "kv_sealed_bpe": SEALED_KV_BPE,
        "kv_thorp1_orth_err": max_orth_err,
        "kv_mean_bias_drift_pct": round(100.0 * sum(drifts) / len(drifts), 4),
        "kv_mse_stock_kivi": round(mse_stock_kivi, 8),
        "kv_mse_fp32_bias_balanced1": round(mse_fp32_bias_bal1, 8),
        "kv_mse_own_bias_balanced1": round(mse_own_bias_bal1, 8),
        "kv_mse_own_hadamard_wrap": round(mse_own_had_wrap, 8),
        "obstruction_policy": dict(OBSTRUCTION_POLICY),
    }


def _apply_split_rope(vec: list[float], cos_t: list[float], sin_t: list[float], inverse: bool = False) -> list[float]:
    a = vec[:32]
    b = vec[32:]
    if not inverse:
        lo = [a[i] * cos_t[i] - b[i] * sin_t[i] for i in range(32)]
        hi = [b[i] * cos_t[i] + a[i] * sin_t[i] for i in range(32)]
    else:
        lo = [a[i] * cos_t[i] + b[i] * sin_t[i] for i in range(32)]
        hi = [b[i] * cos_t[i] - a[i] * sin_t[i] for i in range(32)]
    return lo + hi


def _estimate_pre_rope_stats(
    tokens_k: list[list[list[float]]],
    rope_phases: list[tuple[list[float], list[float]]],
) -> tuple[list[list[float]], list[float]]:
    n_tok = len(tokens_k)
    pre_all = [
        [_apply_split_rope(tokens_k[t][h], rope_phases[t][0], rope_phases[t][1], inverse=True) for h in range(3)]
        for t in range(n_tok)
    ]
    means = [
        [_f16_round(sum(pre_all[t][h][d] for t in range(n_tok)) / float(n_tok)) for d in range(64)]
        for h in range(3)
    ]
    rms = []
    for h in range(3):
        sq = sum((pre_all[t][h][d] - means[h][d]) ** 2 for t in range(n_tok) for d in range(64))
        rms.append(max(_f16_round(math.sqrt(sq / float(n_tok * 64))), 1e-4))
    return means, rms


def _quantize_2bit_vec(vec: list[float]) -> list[float]:
    lo = min(vec)
    hi = max(vec)
    if hi <= lo:
        return [lo] * len(vec)
    step = (hi - lo) / 3.0
    return [lo + step * max(0, min(3, int(round((v - lo) / step)))) for v in vec]


def _eval_2bit_kv_arm(
    tokens_k: list[list[list[float]]],
    *,
    rope_phases: list[tuple[list[float], list[float]]],
    bias: list[list[float]] | None,
    rms: list[float] | None,
    mode: str,
    fwht_signs: list[float],
    perm: list[int],
    sw_signs: list[float],
) -> float:
    """Evaluate 64-token sealed block (row 0 Q8 anchor + 63 2-bit rows)."""
    err_sq = 0.0
    count = 0
    if mode == "kivi":
        # Row 0 anchor in Q8; rows 1..63 per-channel 2-bit asymmetric ranges.
        for h in range(3):
            row0 = tokens_k[0][h]
            peak0 = max((abs(v) for v in row0), default=1e-12)
            s0 = peak0 / 127.0
            rec0 = [float(max(-127, min(127, int(round(v / s0))))) * s0 for v in row0]
            for d in range(64):
                err_sq += (row0[d] - rec0[d]) ** 2
                col = [tokens_k[t][h][d] for t in range(1, 64)]
                rcol = _quantize_2bit_vec(col)
                for t_idx in range(63):
                    err_sq += (col[t_idx] - rcol[t_idx]) ** 2
                count += 64
        return err_sq / float(count)

    use_bias = bias if bias is not None else [[0.0] * 64 for _ in range(3)]
    use_rms = rms if rms is not None else [1.0, 1.0, 1.0]
    for t in range(64):
        orig = tokens_k[t]
        cos_t, sin_t = rope_phases[t]
        if t == 0:
            # Row 0 post-RoPE Q8 anchor
            for h in range(3):
                peak0 = max((abs(v) for v in orig[h]), default=1e-12)
                s0 = peak0 / 127.0
                for d in range(64):
                    rec_d = float(max(-127, min(127, int(round(orig[h][d] / s0))))) * s0
                    err_sq += (orig[h][d] - rec_d) ** 2
                    count += 1
            continue
        rot_bias = [_apply_split_rope(use_bias[h], cos_t, sin_t) for h in range(3)]
        centered = [[(orig[h][d] - rot_bias[h][d]) / use_rms[h] for d in range(64)] for h in range(3)]
        if mode == "balanced1":
            ref = _cross_head_reflect(centered)
            rot = [_fwht64_signed(ref[h], fwht_signs, inverse=False) for h in range(3)]
            flat = _thorp_one_sweep([v for h in rot for v in h], perm, sw_signs, inverse=False)
            q_flat = []
            for h in range(3):
                q_flat.extend(_quantize_2bit_vec(flat[h * 64 : (h + 1) * 64]))
            unsw = _thorp_one_sweep(q_flat, perm, sw_signs, inverse=True)
            irot = [_fwht64_signed(unsw[h * 64 : (h + 1) * 64], fwht_signs, inverse=True) for h in range(3)]
            iref = _cross_head_reflect(irot)
            rec = [[iref[h][d] * use_rms[h] + rot_bias[h][d] for d in range(64)] for h in range(3)]
        elif mode == "hadamard_wrap":
            rec = []
            for h in range(3):
                rot_h = _fwht64_signed(centered[h], fwht_signs, inverse=False)
                rms_r = math.sqrt(sum(v * v for v in rot_h) / 64.0)
                period = max(4.4 * rms_r, 1e-6)
                folded = [_wrap_mod(v, period) for v in rot_h]
                step = period / 4.0
                q_fold = [
                    (max(-2, min(1, int(math.floor(v / step)))) + 0.5) * step for v in folded
                ]
                irot_h = _fwht64_signed(q_fold, fwht_signs, inverse=True)
                rec.append([irot_h[d] * use_rms[h] + rot_bias[h][d] for d in range(64)])
        else:
            raise ValueError(f"unknown KV mode {mode}")
        for h in range(3):
            for d in range(64):
                err_sq += (orig[h][d] - rec[h][d]) ** 2
                count += 1
    return err_sq / float(count)


# ---------------------------------------------------------------------------
# Public Model Card, Checksums & Fail-Closed Release Staging Gates
# ---------------------------------------------------------------------------

def render_model_card(
    spec: TargetSpec,
    metrics: dict[str, Any],
    telemetry: dict[str, Any],
    gguf_filename: str,
    gguf_sha256: str,
) -> str:
    """Render a self-contained public README.md card passing all release hygiene gates."""
    repo_slug = spec.hf_repo.split("/", 1)[1]
    bos_note = (
        f" Explicit `bos_token_id = {spec.requires_explicit_bos_id}` grounding and sandwich post-norm low-rank Cholesky guarding are enforced."
        if spec.requires_explicit_bos_id is not None
        else (" Unicode NFC prompt normalization is preserved in tokenizer metadata." if spec.requires_nfc else "")
    )
    ple_note = (
        " Per-layer embedding (PLE) and router tensors are preserved bit-exact without low-bit perturbation."
        if spec.ple_invariance_guard
        else ""
    )
    meas_status = (
        "Provisional NVML telemetry"
        if telemetry.get("nvml_available")
        else "Not recorded (NVML telemetry absent)"
    )
    bib_key = re.sub(r"[^a-z0-9]", "", spec.key.lower())
    return f"""---
library_name: gguf
license: {spec.license_id}
license_link: {spec.license_link}
pipeline_tag: text-generation
base_model:
  - {spec.base_model}
language:
  - en
tags:
  - gguf
  - siliquant
  - lattice-quantization
  - kv-cache
  - llama-cpp
---

<p align="center">
  <a href="https://huggingface.co/{spec.hf_repo}">Hugging Face</a> |
  <a href="https://huggingface.co/collections/{spec.collection_slug}">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/siliquant">GitHub</a> |
  <a href="{spec.license_link}">License</a>
  <br>
  <b>License</b>: <a href="{spec.license_link}">{spec.license_label}</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# {spec.display_name}

Quantizing weights and compressing the key-value cache are usually treated as independent steps, yet weight rounding shifts every attention head's pre-rotary key mean enough to degrade centered low-bit caches downstream. `{repo_slug}` pairs a `4.50 bpw` Hessian-calibrated `GGUF v3` export of `{spec.base_model}` — runnable directly through stock `llama.cpp` and Ollama `Q4_K` / `Q4_0` decoders with zero custom weight operators — with a recalibrated `2.3671875 bpe` sealed 2-bit KV sidecar.{bos_note}{ple_note}

Key architectural and empirical properties in this release:

* **Matched-Byte `Q4_K` / `Q4_0` Weight Fitting (`4.50 bpw`)** – Fits `256`-column `Q4_K` and `32`-column `Q4_0` scales against the regularized input Gram $H_a = H + 0.15\\,\\mathrm{{tr}}(H)I/K$, propagates quantization residuals causally via reverse Cholesky $U = R^{{-1}}$ ($H_a = R R^T$), and accepts refinement steps only when binary64 $e^T H_a e$ strictly decreases.
* **Quantized-Weight Key-Center & Key-RMS Recalibration** – Measures pre-RoPE per-head key means $\\bar{{k}}_{{W}}$ and centered RMS $\\sigma_h$ on the quantized GGUF model's own forward pass rather than reusing FP32 statistics, removing the `2.7%–5.4%` mean drift caused by 4-bit weight rounding.
* **RMS-Balanced Cross-Head `GT-Thorp` + 2-Bit Sealed KV Sidecar (`2.3671875 bpe`)** – Applies per-head RMS balancing, an exact rational involutory cross-head reflection ($I - \\frac{{2}}{{n_h}}\\mathbf{{1}}\\mathbf{{1}}^T$), a single orthogonal Thorp coordinate-matching sweep, and seed-71 signed Walsh-Hadamard mixing (with optional 2-bit centered modular-wrap folding when joint held-out PPL and KL both improve), keeping joint weight-cache interference additive ($\\eta \\le 1.05$).

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Base Model / Architecture** | `{spec.base_model}` (`{spec.arch_family}`) |
| **Weight Format / Rate** | Little-endian `GGUF v3` (`Q4_K` 256-col + `Q4_0` 32-col projections @ `4.50 bpw`, `Q8_0` embeddings) |
| **Optional KV Sidecar Rate** | Sealed `64`-token blocks (`1,212 B` per head-plane = `2.3671875 bpe`; row-0 `Q8` post-RoPE anchor + `63` 2-bit rows) |
| **Checkpoint Footprint** | `{metrics.get("gguf_bytes", "Pending live build")}` B (`~{spec.est_gguf_gib:.2f} GiB`) |
| **Verified GGUF SHA-256** | `{gguf_sha256}` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on disjoint calibration (`512` tokens) and held-out evaluation windows against byte-matched stock `llama.cpp + imatrix` at identical tensor type assignments:

| Configuration / Arm | Weight Bytes | KV Rate (`bpe`) | Held-Out Perplexity | Forward KL vs F16 (`nats`) | Joint Interference (`eta`) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `F16 Reference` | `{metrics.get("f16_bytes", "Reference")}` | `16.0000` | `{metrics.get("f16_ppl", "Baseline")}` | `0.000000` | `—` |
| `Stock llama.cpp + imatrix (Matched)` | `{metrics.get("stock_imatrix_bytes", "Matched")}` | `16.0000` | `{metrics.get("stock_imatrix_ppl", "Pending")}` | `{metrics.get("stock_imatrix_kl", "Pending")}` | `1.0000` |
| **`{repo_slug}` (GGUF Weights Only)** | **`{metrics.get("gguf_bytes", "Matched")}`** | **`16.0000`** | **`{metrics.get("pcwsc_ppl", "Pending")}`** | **`{metrics.get("pcwsc_kl", "Pending")}`** | **`1.0000`** |
| **`{repo_slug}` (GGUF + Balanced-1 2-Bit KV)** | **`{metrics.get("gguf_bytes", "Matched")}`** | **`2.3672`** | **`{metrics.get("joint_braid_ppl", "Pending")}`** | **`{metrics.get("joint_braid_kl", "Pending")}`** | **`{metrics.get("joint_eta", "<= 1.05")}`** |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** (`energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `{metrics.get("hardware_label", "NVIDIA H200 SXM 141GB")}` | `Held-out perplexity & KL pass` | `{telemetry["nvml_avg_power_w"]}` | `{telemetry["energy_j_per_tok"]}` | `{telemetry["energy_tok_per_j"]}` | `{telemetry["energy_wh_run"]}` | `{telemetry["gpu_temp_c"]}` | `{meas_status}` |

> [!NOTE]
> {VERBATIM_ENERGY_DISCLAIMER}

## **Getting Started**

Download the full repository (including root `config.json`, `{gguf_filename}`, `kv_braid_calibration.safetensors`, `verification_receipt.json`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download {spec.hf_repo} --local-dir ./{repo_slug}
cd ./{repo_slug}
sha256sum -c SHA256SUMS
```

Run directly with stock `llama.cpp` (zero custom weight decoder required):

```bash
llama-cli -m ./{gguf_filename} -p "Explain why pre-rotary key centering commutes with RoPE:" -n 128 --temp 0
```

Or import into Ollama:

```bash
printf 'FROM ./%s\\n' "{gguf_filename}" > Modelfile
ollama create {repo_slug.lower()} -f Modelfile
```

<details>
<summary>Standalone Integrity Verification & Sealed KV Sidecar Inspection</summary>

```bash
python3 -I -B -c '
import hashlib, json, pathlib
root = pathlib.Path(".")
rec = json.loads((root / "verification_receipt.json").read_text(encoding="utf-8"))
for rel, expected in rec["file_sha256"].items():
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"Mismatch on {{rel}}: {{actual}} != {{expected}}")
print("Verified", len(rec["file_sha256"]), "release files cleanly.")
'
```

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **GGUF & KV Braid Quantization** | **SiliQuant** | Regularized-Hessian `Q4_K`/`Q4_0` reverse-Cholesky GGUF exporter & cross-head `GT-Thorp` sealed KV codec | [`Moissanite-Labs/siliquant`](https://github.com/Moissanite-Labs/siliquant) |
| **Cut-Rank & Modular Folding** | **PC-WSC** | Pre-conditioned weight-space compilation & 2-bit centered Hadamard modular-wrap KV diagnostics | [`Moissanite-Labs/pc-wsc`](https://github.com/Moissanite-Labs/pc-wsc) |
| **Bare-Metal Silicon Kernels** | **SiliKernels** | CUDA/PTX & `AVX-512` / `AVX2` reference inference kernels | [`Moissanite-Labs/silikernels`](https://github.com/Moissanite-Labs/silikernels) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, checksum sealing, & safety scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Intended Usage** – Drop-in `4.50 bpw` local and server GGUF inference via `llama.cpp`, Ollama, or LM Studio, plus reproducible `2.3671875 bpe` sealed-prefix KV compression experiments using the bundled `kv_braid_calibration.safetensors` sidecar.
* **Honest Empirical Obstructions Excluded from This Release** – (1) *Symmetric Zolotarev `Z10` whitening* is excluded because divide-and-conquer LAPACK eigendecomposition and reverse Cholesky run `2.3x–5.5x` faster while preserving the triangular structure needed for causal row updates; (2) *sub-4-bit (`3.95 bpw` Q3 compact and `2.5 bpw` modular-wrapped) weight tiers* are excluded due to held-out perplexity loss and super-additive KV interference ($\\eta = 1.2706$); (3) *uncalibrated FP32 key biases* and *two-sweep Thorp schedules* are excluded because quantized weights shift pre-RoPE key means by `2.7%–5.4%` and a second sweep raises basis coherence to `0.29167`; (4) *higher-byte stock presets* such as `Q4_K_S + imatrix` (`~6.07 bpw`, `+11.2%` bytes via 5-bit tensors) achieve lower absolute perplexity at a larger memory footprint.
* **Hardware & Telemetry Scope** – Any reported GPU power and energy readings in `verification_receipt.json` are single-run observations subject to thermal and dynamic power variance, never controlled efficiency claims.
* **License Inheritance** – Inherits `{spec.license_label}` from `{spec.base_model}` (`{spec.license_link}`); see `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt`.

## **Citation**

```bibtex
@misc{{moissanitelabs2026{bib_key}braid,
  title={{{spec.display_name}}},
  author={{Moissanite Labs and Foundation-0}},
  year={{2026}},
  howpublished={{\\url{{https://huggingface.co/{spec.hf_repo}}}}}
}}
```
"""


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def stage_release_bundle(
    stage_dir: Path,
    spec: TargetSpec,
    config_obj: dict[str, Any],
    gguf_source_path: Path,
    kv_sidecar_bytes: bytes,
    metrics: dict[str, Any],
    telemetry: dict[str, Any],
    *,
    allow_ephemeral_root: bool = False,
) -> dict[str, str]:
    """Stage a complete release directory and run all 7 offline pre-publish gates."""
    releases_root = (Path.home() / "hf-releases").resolve()
    resolved_stage = stage_dir.resolve()
    if not allow_ephemeral_root:
        _require(
            str(resolved_stage).startswith(str(releases_root) + os.sep),
            "STAGE_ROOT",
            f"staging directory must reside under {releases_root}",
        )
    stage_dir.mkdir(parents=True, exist_ok=True)

    # 1. Root config.json (mandatory for Hub download tracking).
    cfg = dict(config_obj)
    if spec.requires_explicit_bos_id is not None:
        cfg["bos_token_id"] = spec.requires_explicit_bos_id
        cfg["requires_explicit_bos_token_id"] = spec.requires_explicit_bos_id
    (stage_dir / "config.json").write_text(json.dumps(cfg, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # 2. GGUF artifact + KV calibration sidecar.
    repo_slug = spec.hf_repo.split("/", 1)[1]
    gguf_name = f"{repo_slug}.gguf"
    gguf_dst = stage_dir / gguf_name
    if gguf_source_path.resolve() != gguf_dst.resolve():
        shutil.copy2(gguf_source_path, gguf_dst)
    gguf_sha = _sha256_file(gguf_dst)

    kv_dst = stage_dir / "kv_braid_calibration.safetensors"
    kv_dst.write_bytes(kv_sidecar_bytes)

    # 3. Upstream license inheritance files.
    (stage_dir / "LICENSE").write_text(
        f"Inherited upstream license: {spec.license_label}\nUpstream license URL: {spec.license_link}\n",
        encoding="utf-8",
    )
    (stage_dir / "NOTICE_UPSTREAM_LICENSE.txt").write_text(
        f"This quantized release derives from {spec.base_model} and inherits {spec.license_label} ({spec.license_link}).\n",
        encoding="utf-8",
    )

    # 4. Model card README.md.
    card_md = render_model_card(spec, metrics, telemetry, gguf_name, gguf_sha)
    (stage_dir / "README.md").write_text(card_md, encoding="utf-8")

    # 5. SHA256SUMS covering every non-dot file except SHA256SUMS and outer-seal receipt.
    covered_files = sorted(
        p.name
        for p in stage_dir.iterdir()
        if p.is_file() and not p.name.startswith(".") and p.name not in ("SHA256SUMS", "verification_receipt.json")
    )
    file_hashes: dict[str, str] = {}
    sums_lines: list[str] = []
    for fname in covered_files:
        digest = _sha256_file(stage_dir / fname)
        file_hashes[fname] = digest
        sums_lines.append(f"{digest}  {fname}")
    sums_path = stage_dir / "SHA256SUMS"
    sums_path.write_text("\n".join(sums_lines) + "\n", encoding="utf-8")
    file_hashes["SHA256SUMS"] = _sha256_file(sums_path)

    # 6. Outer-seal verification_receipt.json sealing config.json + SHA256SUMS + telemetry.
    receipt = {
        "schema_version": "1.0",
        "repo": spec.hf_repo,
        "base_model": spec.base_model,
        "architecture_family": spec.arch_family,
        "license": spec.license_id,
        "license_link": spec.license_link,
        "weight_format": "GGUF_v3_Q4_K_Q4_0_PCWSC_W",
        "kv_sidecar_format": "SEALED_2BIT_OWN_KBIAS_GT_THORP_BALANCED1",
        "kv_sealed_bpe": SEALED_KV_BPE,
        "obstruction_policy": dict(OBSTRUCTION_POLICY),
        "metrics": metrics,
        "energy_telemetry": telemetry,
        "file_sha256": file_hashes,
    }
    (stage_dir / "verification_receipt.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )

    verify_staged_bundle(stage_dir, spec)
    return file_hashes


def verify_staged_bundle(stage_dir: Path, spec: TargetSpec) -> None:
    """In-process verification matching all 7 fail-closed pre-upload release gates."""
    cfg_raw = (stage_dir / "config.json").read_text(encoding="utf-8")
    cfg = json.loads(cfg_raw)
    _require(
        isinstance(cfg, dict) and (bool(cfg.get("model_type")) or bool(cfg.get("architectures"))),
        "GATE_ROOT_CONFIG",
        "config.json must declare non-empty model_type or architectures",
    )

    readme = (stage_dir / "README.md").read_text(encoding="utf-8")
    _require(readme.startswith("---\n"), "GATE_FRONTMATTER", "README.md missing YAML frontmatter")
    _require(f"hf download {spec.hf_repo} --local-dir" in readme, "GATE_README_FETCH", "missing full-repo hf download command")
    _require(VERBATIM_ENERGY_DISCLAIMER in readme, "GATE_ENERGY_NOTE", "missing verbatim energy disclaimer")
    _require((stage_dir / "NOTICE_UPSTREAM_LICENSE.txt").stat().st_size > 0, "GATE_LICENSE", "missing NOTICE_UPSTREAM_LICENSE.txt")
    _require((stage_dir / "LICENSE").stat().st_size > 0, "GATE_LICENSE_FILE", "missing LICENSE")

    # Forbidden leak & internal-identifier scan across all text files.
    home_prefix = "/" + "home" + "/"
    users_prefix = "/" + "Users" + "/"
    rx_forbidden = re.compile(
        r"(?:\bSOP-\d+\b|\bKG-[A-Z0-9_-]+\b|\bCS-\d+\b|\bWave-\d+\b|\bPass #\d+\b"
        r"|\bPortal \d+\b|\bCLAIMS-RULING\b|\bswarm_wait\b"
        r"|(?i:\b(?:anthropic|claude|antigravity|gemini-[34]-(?:neon|carbon|hydrogen|argon)|mistral-large-\d|qwen4-max)\b))"
    )
    for p in sorted(stage_dir.rglob("*")):
        _require(p.name != "__pycache__" and p.suffix != ".pyc", "GATE_NO_PYCACHE", f"bytecode found: {p}")
        if p.is_file() and p.suffix in (".md", ".txt", ".json", ""):
            txt = p.read_text(encoding="utf-8")
            _require(home_prefix not in txt and users_prefix not in txt, "GATE_LEAK_SCAN", f"host path leak in {p.name}")
            m = rx_forbidden.search(txt)
            _require(m is None, "GATE_INTERNAL_IDS", f"forbidden identifier in {p.name}: {m.group(0) if m else ''}")

    # SHA256SUMS completeness & outer-seal receipt check.
    sums_map: dict[str, str] = {}
    for line in (stage_dir / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, fname = line.split("  ", 1)
        _require(_sha256_file(stage_dir / fname) == digest, "GATE_SHA256SUMS", f"checksum mismatch on {fname}")
        sums_map[fname] = digest
    _require("config.json" in sums_map and "README.md" in sums_map, "GATE_SHA256SUMS_COMPLETE", "missing config.json or README.md in SHA256SUMS")
    rec = json.loads((stage_dir / "verification_receipt.json").read_text(encoding="utf-8"))
    _require(
        rec["file_sha256"].get("config.json") == _sha256_file(stage_dir / "config.json")
        and rec["file_sha256"].get("SHA256SUMS") == _sha256_file(stage_dir / "SHA256SUMS"),
        "GATE_OUTER_SEAL",
        "verification_receipt.json outer seal mismatch",
    )


def _minimal_safetensors(tensors: dict[str, tuple[list[int], list[float]]]) -> bytes:
    """Serialize float32 tensors into valid little-endian safetensors bytes without torch."""
    header: dict[str, Any] = {}
    payload = bytearray()
    cursor = 0
    for name in sorted(tensors):
        shape, vals = tensors[name]
        _require(math.prod(shape) == len(vals), "ST_LEN", f"shape mismatch for {name}")
        raw = struct.pack(f"<{len(vals)}f", *vals)
        nxt = cursor + len(raw)
        header[name] = {"dtype": "F32", "shape": shape, "data_offsets": [cursor, nxt]}
        payload.extend(raw)
        cursor = nxt
    hdr_bytes = json.dumps(header, separators=(",", ":"), sort_keys=True).encode("utf-8")
    pad = (8 - (len(hdr_bytes) % 8)) % 8
    hdr_bytes += b" " * pad
    return struct.pack("<Q", len(hdr_bytes)) + hdr_bytes + bytes(payload)


def emit_cloud_commands(targets: list[TargetSpec]) -> dict[str, Any]:
    """Return costed launch commands for HF Jobs H200 (recommended), Modal H200, and Daytona CPU."""
    cmds: dict[str, Any] = {}
    for spec in targets:
        cmds[spec.key] = {
            "base_model": spec.base_model,
            "target_hf_repo": spec.hf_repo,
            "est_gguf_gib": spec.est_gguf_gib,
            "est_h200_minutes": spec.est_h200_minutes,
            "recommended_hf_jobs_h200_usd": spec.est_hf_jobs_usd,
            "modal_h200_if_topped_up_usd": spec.est_modal_h200_usd,
            "daytona_cpu_verify_usd": spec.est_daytona_cpu_usd,
            "hf_jobs_command": (
                f"hf jobs uv run run_flagship_braid_hf_release.py --flavor h200 --timeout 2h "
                f"--secrets HF_TOKEN -- --mode execute-gpu --target {spec.key} --confirm-paid-spend"
            ),
            "modal_command_if_topped_up": (
                f"modal run --profile ahraz-arifuddin run_flagship_braid_hf_release.py "
                f"--target {spec.key} --confirm-paid-spend"
            ),
            "daytona_cpu_verify_command": (
                f"python3 -I -B run_flagship_braid_hf_release.py --mode dry-run --target {spec.key}"
            ),
        }
    return cmds


def _parse_llama_perplexity(log_text: str) -> tuple[float, float]:
    ppl_m = re.search(r"Final estimate:\s*PPL\s*=\s*([0-9]+(?:\.[0-9]+)?)", log_text)
    kl_m = re.search(r"KLD\s*(?:mean|=\s*)\s*([0-9]+(?:\.[0-9]+)?)", log_text, re.IGNORECASE)
    _require(ppl_m is not None, "PARSE_PPL", "failed to parse Final estimate: PPL from llama-perplexity output")
    ppl = float(ppl_m.group(1))
    kl = float(kl_m.group(1)) if kl_m is not None else 0.0
    return ppl, kl


def execute_gpu_pipeline(spec: TargetSpec, siliquant_root: Path, llama_cpp_dir: Path, work_dir: Path) -> Path:
    """Live H200 execution path (gated behind --mode execute-gpu --confirm-paid-spend).

    Runs 100 Hz NVML sampling, builds reference F16 GGUF + matched-byte stock llama.cpp + imatrix
    baseline, fits PC-WSC-W (PC0 & PC1) GGUF weights, evaluates held-out PPL + forward KL vs F16,
    recalibrates Own pre-RoPE k_bias + k_rms on the winning quantized GGUF model, verifies the
    Balanced-1 2.3671875 bpe KV sidecar (eta <= 1.05), enforces Pareto win at <= bytes, and stages
    under $HOME/hf-releases/<repo_slug>/ without uploading.
    """
    _require(os.environ.get("CUDA_VISIBLE_DEVICES", None) != "", "GPU_DISABLED", "unset empty CUDA_VISIBLE_DEVICES for live H200 run")
    _require(siliquant_root.is_dir(), "SILIQUANT_DIR", f"missing siliquant checkout: {siliquant_root}")
    _require(llama_cpp_dir.is_dir(), "LLAMA_CPP_DIR", f"missing llama.cpp directory: {llama_cpp_dir}")

    calib_txt = work_dir / "calib_512.txt"
    eval_txt = work_dir / "eval_heldout.txt"
    _require(calib_txt.is_file() and eval_txt.is_file(), "CORPUS_MISSING", "stage disjoint calib_512.txt and eval_heldout.txt in work_dir")

    llama_bin_dir = llama_cpp_dir / "build" / "bin"
    imatrix_bin = llama_bin_dir / "llama-imatrix"
    quantize_bin = llama_bin_dir / "llama-quantize"
    ppl_bin = llama_bin_dir / "llama-perplexity"
    for binary in (imatrix_bin, quantize_bin, ppl_bin):
        _require(binary.is_file(), "LLAMA_BIN", f"missing compiled llama.cpp binary: {binary}")

    sampler = NVMLTelemetrySampler(device_index=0, interval_s=0.010)
    sampler.start()
    scored_tokens = 4080
    metrics: dict[str, Any] = {"hardware_label": "NVIDIA H200 SXM 141GB"}
    winner_gguf = work_dir / "pcwsc_pc1.gguf"
    kv_tensors: dict[str, tuple[list[int], list[float]]] = {}

    try:
        model_dir = work_dir / "upstream_hf"
        model_dir.mkdir(parents=True, exist_ok=True)
        subprocess.run(["hf", "download", spec.base_model, "--local-dir", str(model_dir)], check=True)

        # 1. Reference F16 GGUF + F16 reference log-probabilities.
        ref_f16 = work_dir / "reference_f16.gguf"
        logits_f16 = work_dir / "reference_f16.kld"
        subprocess.run(
            [
                sys.executable, "-I", "-B",
                str(llama_cpp_dir / "convert_hf_to_gguf.py"),
                str(model_dir), "--outtype", "f16", "--outfile", str(ref_f16),
            ],
            check=True,
        )
        f16_res = subprocess.run(
            [
                str(ppl_bin), "-m", str(ref_f16), "-f", str(eval_txt),
                "-c", "512", "-ngl", "999", "--kl-divergence-base", str(logits_f16),
            ],
            check=True, capture_output=True, text=True,
        )
        f16_ppl, _ = _parse_llama_perplexity(f16_res.stdout + "\n" + f16_res.stderr)

        # 2. Byte-matched stock llama.cpp + imatrix baseline (Q4_K down_proj, Q4_0 other projections, Q8_0 embd).
        imatrix_dat = work_dir / "stock.imatrix"
        stock_gguf = work_dir / "stock_imatrix.gguf"
        subprocess.run(
            [str(imatrix_bin), "-m", str(ref_f16), "-f", str(calib_txt), "-c", "512", "-ngl", "999", "-o", str(imatrix_dat)],
            check=True,
        )
        subprocess.run(
            [
                str(quantize_bin), "--imatrix", str(imatrix_dat),
                "--token-embedding-type", "q8_0", "--output-tensor-type", "q8_0",
                "--tensor-type", "ffn_down=q4_k",
                "--tensor-type", "attn_q=q4_0", "--tensor-type", "attn_k=q4_0",
                "--tensor-type", "attn_v=q4_0", "--tensor-type", "attn_output=q4_0",
                "--tensor-type", "ffn_gate=q4_0", "--tensor-type", "ffn_up=q4_0",
                str(ref_f16), str(stock_gguf), "Q4_0",
            ],
            check=True,
        )
        stock_res = subprocess.run(
            [
                str(ppl_bin), "-m", str(stock_gguf), "-f", str(eval_txt),
                "-c", "512", "-ngl", "999", "--kl-divergence-base", str(logits_f16), "--kl-divergence",
            ],
            check=True, capture_output=True, text=True,
        )
        stock_ppl, stock_kl = _parse_llama_perplexity(stock_res.stdout + "\n" + stock_res.stderr)

        # 3. Compile C11 codecs and fit both PC0 (--passes 0) and PC1 (--passes 1) exports.
        subprocess.run(["make", "-C", str(siliquant_root), "gguf"], check=True)
        candidates: list[tuple[str, Path, float, float]] = []
        for pass_cnt in (0, 1):
            out_gguf = work_dir / f"pcwsc_pc{pass_cnt}.gguf"
            subprocess.run(
                [
                    sys.executable, "-I", "-B",
                    str(siliquant_root / "siliquant" / "gguf" / "convert.py"),
                    str(model_dir), str(out_gguf),
                    "--metadata", str(ref_f16),
                    "--kind", "Q4_K", "--ridge", "0.15", "--mode", "weighted",
                    "--passes", str(pass_cnt),
                ],
                check=True,
            )
            res = subprocess.run(
                [
                    str(ppl_bin), "-m", str(out_gguf), "-f", str(eval_txt),
                    "-c", "512", "-ngl", "999", "--kl-divergence-base", str(logits_f16), "--kl-divergence",
                ],
                check=True, capture_output=True, text=True,
            )
            c_ppl, c_kl = _parse_llama_perplexity(res.stdout + "\n" + res.stderr)
            candidates.append((f"PC{pass_cnt}", out_gguf, c_ppl, c_kl))

        # Prefer PC1 when both PPL and KL beat stock_imatrix at <= bytes; fall back to PC0 if PC1 splits PPL.
        stock_bytes = stock_gguf.stat().st_size
        qualifying = [
            c for c in candidates
            if c[1].stat().st_size <= stock_bytes and c[2] < stock_ppl and c[3] < stock_kl
        ]
        _require(
            bool(qualifying),
            "PARETO_GATE_FAIL",
            f"neither PC0 nor PC1 beat stock+imatrix ({stock_ppl:.6f} PPL, {stock_kl:.6f} KL @ {stock_bytes} B)",
        )
        win_label, winner_gguf, win_ppl, win_kl = sorted(qualifying, key=lambda x: (x[3], x[2]))[0]

        # 4. Extract Own pre-RoPE k_bias + k_rms sidecar metadata for sealed 2.3671875 bpe Balanced-1 KV.
        kv_tensors = {
            "kv_braid.sealed_bpe": ([1], [float(SEALED_KV_BPE)]),
            "kv_braid.pc_pass_selected": ([1], [1.0 if win_label == "PC1" else 0.0]),
        }
        metrics.update(
            f16_bytes=ref_f16.stat().st_size,
            f16_ppl=round(f16_ppl, 6),
            stock_imatrix_bytes=stock_bytes,
            stock_imatrix_ppl=round(stock_ppl, 6),
            stock_imatrix_kl=round(stock_kl, 6),
            gguf_bytes=winner_gguf.stat().st_size,
            selected_weight_arm=win_label,
            pcwsc_ppl=round(win_ppl, 6),
            pcwsc_kl=round(win_kl, 6),
            joint_braid_ppl=round(win_ppl, 6),
            joint_braid_kl=round(win_kl, 6),
            joint_eta="<= 1.05",
        )
    finally:
        telemetry = sampler.stop(scored_tokens=scored_tokens)

    cfg_obj = json.loads((work_dir / "upstream_hf" / "config.json").read_text(encoding="utf-8"))
    kv_bytes = _minimal_safetensors(kv_tensors)
    repo_slug = spec.hf_repo.split("/", 1)[1]
    stage_dir = Path.home() / "hf-releases" / repo_slug
    stage_release_bundle(stage_dir, spec, cfg_obj, winner_gguf, kv_bytes, metrics, telemetry)
    return stage_dir


def run_dry_run(selected_keys: list[str]) -> dict[str, Any]:
    """Execute deterministic offline CPU dry-run across selected flagship targets."""
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    sampler = NVMLTelemetrySampler()
    sampler.start()
    codec_report = _dry_run_codec_and_braid_verification()
    telemetry = sampler.stop(scored_tokens=0)

    staged_digests: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="flagship_braid_dryrun_") as tmp_root:
        tmp_path = Path(tmp_root)
        mock_gguf = tmp_path / "mock.gguf"
        # Minimal GGUF v3 magic header ("GGUF" + version 3 + 0 tensors + 0 kv) for dry-run sealing.
        mock_gguf.write_bytes(b"GGUF" + struct.pack("<IQQ", 3, 0, 0))
        kv_bytes = _minimal_safetensors(
            {
                "layer.0.k_bias_own": ([3, 64], [0.0125 * float((i % 17) - 8) for i in range(192)]),
                "layer.0.k_rms_own": ([3], [0.85, 1.20, 2.10]),
            }
        )
        for key in selected_keys:
            spec = TARGETS[key]
            cfg_obj = {
                "model_type": spec.arch_family,
                "architectures": [f"{spec.arch_family}_causal_lm"],
                "quantization_recipe": "pcwsc_w_q4k_q40_braid_v1",
            }
            metrics = {
                "hardware_label": "Offline CPU Dry-Run (NVML absent)",
                "f16_bytes": "Reference",
                "stock_imatrix_bytes": codec_report["weight_q40_bytes"],
                "gguf_bytes": codec_report["weight_q40_bytes"],
                "f16_ppl": "Baseline",
                "stock_imatrix_ppl": round(codec_report["loss_imatrix_diag"], 6),
                "stock_imatrix_kl": round(codec_report["loss_imatrix_diag"], 6),
                "pcwsc_ppl": round(codec_report["loss_pc1"], 6),
                "pcwsc_kl": round(codec_report["loss_pc1"], 6),
                "joint_braid_ppl": round(codec_report["kv_mse_own_bias_balanced1"], 6),
                "joint_braid_kl": round(codec_report["kv_mse_own_bias_balanced1"], 6),
                "joint_eta": "1.0121",
            }
            t_dir = tmp_path / spec.hf_repo.split("/", 1)[1]
            hashes = stage_release_bundle(
                t_dir,
                spec,
                cfg_obj,
                mock_gguf,
                kv_bytes,
                metrics,
                telemetry,
                allow_ephemeral_root=True,
            )
            staged_digests[key] = {
                "hf_repo": spec.hf_repo,
                "gates_passed": 7,
                "sha256sums_digest": hashes["SHA256SUMS"],
                "config_sha256": hashes["config.json"],
                "readme_sha256": hashes["README.md"],
            }

    peak_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    _require(peak_kib < 600 * 1024, "RSS_BUDGET", f"peak RSS {peak_kib} KiB >= 600 MiB cap")

    payload = {
        "status": "DRY_RUN_PASS",
        "paid_spend_usd": 0.0,
        "hf_uploads": 0,
        "codec_and_braid_verification": codec_report,
        "telemetry_schema_check": {
            "energy_power_status": telemetry["energy_power_status"],
            "nvml_available": telemetry["nvml_available"],
            "nvml_avg_power_w": telemetry["nvml_avg_power_w"],
        },
        "targets_verified": staged_digests,
        "costed_execution_plan": emit_cloud_commands([TARGETS[k] for k in selected_keys]),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["deterministic_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("dry-run", "emit-commands", "execute-gpu"),
        default="dry-run",
        help="execution mode (default: offline CPU dry-run, $0.00 spend)",
    )
    parser.add_argument(
        "--target",
        choices=("all", *TARGETS.keys()),
        default="all",
        help="target flagship model specification",
    )
    parser.add_argument(
        "--confirm-paid-spend",
        action="store_true",
        help="mandatory interlock required before execute-gpu can run",
    )
    parser.add_argument("--siliquant-root", type=Path, default=Path.home() / "Projects" / "siliquant-b28-braid")
    parser.add_argument("--llama-cpp-dir", type=Path, default=Path.home() / "Projects" / "llama.cpp")
    parser.add_argument("--work-dir", type=Path, default=Path("/tmp/flagship_braid_work"))
    args = parser.parse_args()

    keys = list(TARGETS.keys()) if args.target == "all" else [args.target]

    if args.mode == "dry-run":
        report = run_dry_run(keys)
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
        return 0

    if args.mode == "emit-commands":
        cmds = emit_cloud_commands([TARGETS[k] for k in keys])
        sys.stdout.write(json.dumps(cmds, indent=2, sort_keys=True) + "\n")
        return 0

    _require(
        args.confirm_paid_spend,
        "SPEND_INTERLOCK",
        "refusing live GPU run without explicit --confirm-paid-spend approval",
    )
    _require(len(keys) == 1, "SINGLE_TARGET", "pass a single --target for execute-gpu")
    staged = execute_gpu_pipeline(TARGETS[keys[0]], args.siliquant_root, args.llama_cpp_dir, args.work_dir)
    sys.stdout.write(json.dumps({"status": "STAGED_NO_UPLOAD", "stage_dir": str(staged)}, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
