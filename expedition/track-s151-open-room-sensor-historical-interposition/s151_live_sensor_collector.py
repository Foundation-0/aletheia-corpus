#!/usr/bin/env python3
"""Track S151 (PREREG-W20) Passive Open-Room Multi-Modal Invariant Collector.

Strictly passive, zero-raw-media, zero-identifier in-memory reducer for the
authorized open-room sensor window (hard-capped at 2026-11-26 05:45:00 CST =
epoch 1795693500, 15 minutes before the 06:00:07 CST window expiry).

No raw images, raw video frames, raw audio waveforms, Wi-Fi SSIDs, MAC/BSSIDs,
or power/energy telemetry are ever written to disk.
"""

from __future__ import annotations

import argparse
import glob
import json
import math
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

import numpy as np

# Hard non-negotiable ceiling: 2026-11-26 05:45:00 CST (11:45:00 UTC),
# 15 minutes prior to the 06:00:07 CST window expiry.
ABSOLUTE_HARD_STOP_EPOCH = 1795693500

MIC_DEVICE_DEFAULT = (
    "alsa_input.pci-0000_00_1f.3-platform-skl_hda_dsp_generic.HiFi__Mic1__source"
)
MIC_SAMPLE_RATE = 48000
MIC_CHANNELS = 4
MIC_RING_SECONDS = 4
MIC_RING_SAMPLES = MIC_SAMPLE_RATE * MIC_RING_SECONDS
MIC_CHUNK_SAMPLES = 4800  # 0.1 s

VIS_W, VIS_H = 640, 480
IR_W, IR_H = 640, 360
GRID_ROWS, GRID_COLS = 12, 16

CANONICAL_AUDIO_BANDS = (
    ("b_20_55", 20.0, 55.0),
    ("b_55_65", 55.0, 65.0),
    ("b_65_115", 65.0, 115.0),
    ("b_115_125", 115.0, 125.0),
    ("b_125_175", 125.0, 175.0),
    ("b_175_185", 175.0, 185.0),
    ("b_185_250", 185.0, 250.0),
    ("b_250_500", 250.0, 500.0),
    ("b_500_1000", 500.0, 1000.0),
    ("b_1000_2000", 1000.0, 2000.0),
    ("b_2000_4000", 2000.0, 4000.0),
    ("b_4000_12000", 4000.0, 12000.0),
)

CSD_BANDS = (
    ("sub_20_55", 20.0, 55.0),
    ("mains_58_62", 58.0, 62.0),
    ("fan_40_160", 40.0, 160.0),
    ("harm_118_122", 118.0, 122.0),
    ("lowmid_160_500", 160.0, 500.0),
    ("mid_500_2000", 500.0, 2000.0),
    ("high_2000_8000", 2000.0, 8000.0),
)

ENV_ACORR_LAGS_MS = (5, 10, 15, 20, 25, 30, 40, 50, 75, 100, 150, 200)
MAINS_EXCLUSION_HZ = (60.0, 120.0, 180.0, 240.0, 300.0, 360.0)


def _round_list(arr: np.ndarray, digits: int = 3) -> list[Any]:
    return np.round(arr.astype(np.float64), digits).tolist()


def _safe_read_int(path: str) -> int | None:
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return int(fh.read().strip())
    except OSError:
        return None
    except ValueError:
        return None


def _discover_hwmon_sensors() -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    """Discover fan RPM and temperature sensors only (zero power/energy reads)."""
    fan_paths: list[tuple[str, str]] = []
    temp_paths: list[tuple[str, str]] = []
    for hw_dir in sorted(glob.glob("/sys/class/hwmon/hwmon*")):
        name_file = os.path.join(hw_dir, "name")
        try:
            with open(name_file, "r", encoding="utf-8") as fh:
                chip = fh.read().strip()
        except OSError:
            chip = os.path.basename(hw_dir)
        for fp in sorted(glob.glob(os.path.join(hw_dir, "fan*_input"))):
            idx = os.path.basename(fp).replace("_input", "")
            fan_paths.append((f"{chip}_{idx}", fp))
        for tp in sorted(glob.glob(os.path.join(hw_dir, "temp*_input"))):
            idx = os.path.basename(tp).replace("_input", "")
            label_file = tp.replace("_input", "_label")
            lbl = idx
            if os.path.exists(label_file):
                try:
                    with open(label_file, "r", encoding="utf-8") as fh:
                        raw_lbl = fh.read().strip().lower().replace(" ", "_")
                    if raw_lbl:
                        lbl = f"{idx}_{raw_lbl}"
                except OSError:
                    pass
            temp_paths.append((f"{chip}_{lbl}", tp))
    return fan_paths, temp_paths


def _read_wireless_anon() -> dict[str, Any]:
    """Read strictly anonymized numeric RF link/dBm metrics (zero SSID/MAC)."""
    out: dict[str, Any] = {
        "present": False,
        "link_qual": None,
        "signal_dbm": None,
        "noise_dbm": None,
        "missed_beacon": None,
        "misc_discard": None,
    }
    try:
        with open("/proc/net/wireless", "r", encoding="utf-8") as fh:
            lines = fh.readlines()
    except OSError:
        return out
    for line in lines[2:]:
        parts = line.split()
        if len(parts) < 11:
            continue
        iface = parts[0].rstrip(":")
        if iface.startswith("wl"):
            try:
                out["present"] = True
                out["link_qual"] = float(parts[2].rstrip("."))
                out["signal_dbm"] = float(parts[3].rstrip("."))
                out["noise_dbm"] = float(parts[4].rstrip("."))
                out["misc_discard"] = int(parts[9])
                out["missed_beacon"] = int(parts[10])
                break
            except ValueError:
                continue
    return out


def _read_hinge_angles() -> list[int | None]:
    base = "/sys/bus/iio/devices/iio:device0"
    return [
        _safe_read_int(os.path.join(base, f"in_angl{i}_raw")) for i in range(3)
    ]


def _read_load_and_cpufreq() -> tuple[float | None, int | None]:
    load_1m: float | None = None
    try:
        with open("/proc/loadavg", "r", encoding="utf-8") as fh:
            load_1m = float(fh.read().split()[0])
    except (OSError, ValueError, IndexError):
        pass
    cpu_khz = _safe_read_int(
        "/sys/devices/system/cpu/cpu0/cpufreq/scaling_cur_freq"
    )
    return load_1m, cpu_khz


def _row_col_spatial_fft_24(img_2d: np.ndarray) -> tuple[list[float], list[float]]:
    """Compute top-24 low spatial-frequency power bins of row/col means (captures
    CMOS rolling-shutter mains flicker without storing any image geometry)."""
    row_sig = img_2d.mean(axis=1)
    row_sig = row_sig - row_sig.mean()
    # Linear detrend to remove vertical illumination gradient
    xr = np.linspace(-1.0, 1.0, row_sig.shape[0], dtype=np.float64)
    slope_r = float(np.dot(row_sig, xr) / (np.dot(xr, xr) + 1e-12))
    row_det = row_sig - slope_r * xr
    row_p = np.abs(np.fft.rfft(row_det)) ** 2 / max(1, row_det.shape[0])

    col_sig = img_2d.mean(axis=0)
    col_sig = col_sig - col_sig.mean()
    xc = np.linspace(-1.0, 1.0, col_sig.shape[0], dtype=np.float64)
    slope_c = float(np.dot(col_sig, xc) / (np.dot(xc, xc) + 1e-12))
    col_det = col_sig - slope_c * xc
    col_p = np.abs(np.fft.rfft(col_det)) ** 2 / max(1, col_det.shape[0])

    return (
        _round_list(row_p[1:25], 5),
        _round_list(col_p[1:25], 5),
    )


def _compute_boundary_interior_stats(
    block_2d: np.ndarray, grad_2d: np.ndarray
) -> list[float]:
    bmask = np.zeros(block_2d.shape, dtype=bool)
    bmask[0, :] = True
    bmask[-1, :] = True
    bmask[:, 0] = True
    bmask[:, -1] = True
    imask = ~bmask
    return [
        round(float(np.var(block_2d[bmask])), 5),
        round(float(np.var(block_2d[imask])), 5),
        round(float(np.mean(grad_2d[bmask])), 5),
        round(float(np.mean(grad_2d[imask])), 5),
    ]


class VisibleCameraWorker:
    """In-memory reducer for /dev/video0 (640x480 visible RGB)."""

    def __init__(self, device: str, fps: int, stop_event: threading.Event) -> None:
        self.device = device
        self.fps = fps
        self.stop_event = stop_event
        self.lock = threading.Lock()
        self.proc: subprocess.Popen[bytes] | None = None
        self.thread: threading.Thread | None = None
        self.frames_seen = 0
        self.latest_summary: dict[str, Any] | None = None
        self.latest_ts = 0.0
        # 4.0-second rolling global luminance + RGB + 4-quadrant temporal trace
        self.ring_len = fps * 4
        self.luma_ring = np.zeros(self.ring_len, dtype=np.float64)
        self.quad_ring = np.zeros((self.ring_len, 4), dtype=np.float64)
        self.ring_idx = 0
        self.ring_filled = 0
        self.error: str | None = None

    def start(self) -> None:
        cmd = [
            "ffmpeg",
            "-hide_banner",
            "-loglevel",
            "error",
            "-f",
            "v4l2",
            "-input_format",
            "yuyv422",
            "-video_size",
            f"{VIS_W}x{VIS_H}",
            "-framerate",
            str(self.fps),
            "-i",
            self.device,
            "-f",
            "rawvideo",
            "-pix_fmt",
            "rgb24",
            "pipe:1",
        ]
        self.proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=VIS_W * VIS_H * 3 * 2,
        )
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def _run(self) -> None:
        frame_bytes = VIS_W * VIS_H * 3
        stdout = self.proc.stdout if self.proc is not None else None
        if stdout is None:
            return
        bh = VIS_H // GRID_ROWS
        bw = VIS_W // GRID_COLS
        while not self.stop_event.is_set():
            buf = stdout.read(frame_bytes)
            if len(buf) < frame_bytes:
                if not self.stop_event.is_set():
                    self.error = f"short_read:{len(buf)}"
                break
            arr = np.frombuffer(buf, dtype=np.uint8).reshape(VIS_H, VIS_W, 3)
            # Fast temporal luminance scalars for every frame (for flicker PSD)
            arr_f = arr.astype(np.float32)
            luma = (
                0.299 * arr_f[:, :, 0]
                + 0.587 * arr_f[:, :, 1]
                + 0.114 * arr_f[:, :, 2]
            )
            luma_mean = float(luma.mean())
            q0 = float(luma[: VIS_H // 2, : VIS_W // 2].mean())
            q1 = float(luma[: VIS_H // 2, VIS_W // 2 :].mean())
            q2 = float(luma[VIS_H // 2 :, : VIS_W // 2].mean())
            q3 = float(luma[VIS_H // 2 :, VIS_W // 2 :].mean())

            now_m = time.monotonic()
            # Full 12x16 spatial invariant reduction at ~2 Hz (every fps//2 frames)
            compute_full = (self.frames_seen % max(1, self.fps // 2)) == 0
            summary: dict[str, Any] | None = None
            if compute_full:
                blocks_rgb = (
                    arr_f.reshape(GRID_ROWS, bh, GRID_COLS, bw, 3)
                    .mean(axis=(1, 3))
                )
                blocks_luma = (
                    0.299 * blocks_rgb[:, :, 0]
                    + 0.587 * blocks_rgb[:, :, 1]
                    + 0.114 * blocks_rgb[:, :, 2]
                )
                gx = np.diff(luma, axis=1, append=luma[:, -1:])
                gy = np.diff(luma, axis=0, append=luma[-1:, :])
                gmag = np.sqrt(gx * gx + gy * gy)
                blocks_grad = (
                    gmag.reshape(GRID_ROWS, bh, GRID_COLS, bw).mean(axis=(1, 3))
                )
                flat_rgb = blocks_rgb.reshape(-1, 3).astype(np.float64)
                rgb_cov = np.cov(flat_rgb, rowvar=False)
                bi_stats = _compute_boundary_interior_stats(
                    blocks_luma, blocks_grad
                )
                row_fft, col_fft = _row_col_spatial_fft_24(luma)
                summary = {
                    "frame_count": self.frames_seen + 1,
                    "global_rgb_mean": [
                        round(float(arr_f[:, :, c].mean()), 4) for c in range(3)
                    ],
                    "global_rgb_std": [
                        round(float(arr_f[:, :, c].std()), 4) for c in range(3)
                    ],
                    "luma_mean": round(luma_mean, 4),
                    "luma_std": round(float(luma.std()), 4),
                    "boundary_interior": bi_stats,
                    "rgb_block_cov": _round_list(rgb_cov, 4),
                    "block_rgb_12x16x3": _round_list(blocks_rgb, 2),
                    "block_grad_12x16": _round_list(blocks_grad, 3),
                    "row_fft_k1_24": row_fft,
                    "col_fft_k1_24": col_fft,
                }

            with self.lock:
                self.frames_seen += 1
                idx = self.ring_idx
                self.luma_ring[idx] = luma_mean
                self.quad_ring[idx, 0] = q0
                self.quad_ring[idx, 1] = q1
                self.quad_ring[idx, 2] = q2
                self.quad_ring[idx, 3] = q3
                self.ring_idx = (idx + 1) % self.ring_len
                if self.ring_filled < self.ring_len:
                    self.ring_filled += 1
                if summary is not None:
                    self.latest_summary = summary
                    self.latest_ts = now_m

    def snapshot_1hz(self) -> dict[str, Any] | None:
        with self.lock:
            if self.latest_summary is None:
                return None
            out = dict(self.latest_summary)
            out["frames_total"] = self.frames_seen
            return out

    def snapshot_flicker_psd(self) -> dict[str, Any] | None:
        with self.lock:
            if self.ring_filled < self.ring_len:
                return None
            idx = self.ring_idx
            sig = np.concatenate([self.luma_ring[idx:], self.luma_ring[:idx]])
            quads = np.concatenate(
                [self.quad_ring[idx:], self.quad_ring[:idx]], axis=0
            )
        win = np.hanning(self.ring_len)
        norm = float(np.sum(win * win)) + 1e-12
        s0 = (sig - sig.mean()) * win
        psd = (np.abs(np.fft.rfft(s0)) ** 2) / norm
        freqs = np.fft.rfftfreq(self.ring_len, d=1.0 / self.fps)
        quad_psds = []
        for q in range(4):
            sq = (quads[:, q] - quads[:, q].mean()) * win
            quad_psds.append(_round_list((np.abs(np.fft.rfft(sq)) ** 2) / norm, 7))
        return {
            "fps": self.fps,
            "n_samples": self.ring_len,
            "freqs_hz": _round_list(freqs, 4),
            "global_luma_psd": _round_list(psd, 7),
            "quad_luma_psds": quad_psds,
        }

    def stop(self) -> None:
        if self.proc is not None:
            try:
                self.proc.terminate()
                self.proc.wait(timeout=2.0)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=2.0)
            except OSError:
                pass
        if self.thread is not None and self.thread.is_alive():
            self.thread.join(timeout=2.0)


class IrCameraWorker:
    """In-memory reducer for /dev/video2 (640x360 Near-IR grayscale)."""

    def __init__(self, device: str, fps: int, stop_event: threading.Event) -> None:
        self.device = device
        self.fps = fps
        self.stop_event = stop_event
        self.lock = threading.Lock()
        self.proc: subprocess.Popen[bytes] | None = None
        self.thread: threading.Thread | None = None
        self.frames_seen = 0
        self.latest_summary: dict[str, Any] | None = None
        self.latest_ts = 0.0
        self.ring_len = fps * 4
        self.mean_ring = np.zeros(self.ring_len, dtype=np.float64)
        self.ring_idx = 0
        self.ring_filled = 0
        self.error: str | None = None

    def start(self) -> None:
        cmd = [
            "ffmpeg",
            "-hide_banner",
            "-loglevel",
            "error",
            "-f",
            "v4l2",
            "-input_format",
            "gray",
            "-video_size",
            f"{IR_W}x{IR_H}",
            "-framerate",
            str(self.fps),
            "-i",
            self.device,
            "-f",
            "rawvideo",
            "-pix_fmt",
            "gray",
            "pipe:1",
        ]
        self.proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=IR_W * IR_H * 2,
        )
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def _run(self) -> None:
        frame_bytes = IR_W * IR_H
        stdout = self.proc.stdout if self.proc is not None else None
        if stdout is None:
            return
        bh = IR_H // GRID_ROWS
        bw = IR_W // GRID_COLS
        while not self.stop_event.is_set():
            buf = stdout.read(frame_bytes)
            if len(buf) < frame_bytes:
                if not self.stop_event.is_set():
                    self.error = f"short_read:{len(buf)}"
                break
            arr_f = np.frombuffer(buf, dtype=np.uint8).reshape(IR_H, IR_W).astype(
                np.float32
            )
            ir_mean = float(arr_f.mean())
            now_m = time.monotonic()
            compute_full = (self.frames_seen % max(1, self.fps // 2)) == 0
            summary: dict[str, Any] | None = None
            if compute_full:
                blocks_ir = arr_f.reshape(GRID_ROWS, bh, GRID_COLS, bw).mean(
                    axis=(1, 3)
                )
                gx = np.diff(arr_f, axis=1, append=arr_f[:, -1:])
                gy = np.diff(arr_f, axis=0, append=arr_f[-1:, :])
                gmag = np.sqrt(gx * gx + gy * gy)
                blocks_grad = gmag.reshape(GRID_ROWS, bh, GRID_COLS, bw).mean(
                    axis=(1, 3)
                )
                bi_stats = _compute_boundary_interior_stats(
                    blocks_ir, blocks_grad
                )
                row_fft, col_fft = _row_col_spatial_fft_24(arr_f)
                p10, p50, p90 = np.percentile(arr_f, [10, 50, 90])
                summary = {
                    "frame_count": self.frames_seen + 1,
                    "ir_mean": round(ir_mean, 4),
                    "ir_std": round(float(arr_f.std()), 4),
                    "ir_percentiles": [
                        round(float(p10), 2),
                        round(float(p50), 2),
                        round(float(p90), 2),
                    ],
                    "boundary_interior": bi_stats,
                    "block_ir_12x16": _round_list(blocks_ir, 2),
                    "block_grad_12x16": _round_list(blocks_grad, 3),
                    "row_fft_k1_24": row_fft,
                    "col_fft_k1_24": col_fft,
                }
            with self.lock:
                self.frames_seen += 1
                idx = self.ring_idx
                self.mean_ring[idx] = ir_mean
                self.ring_idx = (idx + 1) % self.ring_len
                if self.ring_filled < self.ring_len:
                    self.ring_filled += 1
                if summary is not None:
                    self.latest_summary = summary
                    self.latest_ts = now_m

    def snapshot_1hz(self) -> dict[str, Any] | None:
        with self.lock:
            if self.latest_summary is None:
                return None
            out = dict(self.latest_summary)
            out["frames_total"] = self.frames_seen
            return out

    def snapshot_flicker_psd(self) -> dict[str, Any] | None:
        with self.lock:
            if self.ring_filled < self.ring_len:
                return None
            idx = self.ring_idx
            sig = np.concatenate([self.mean_ring[idx:], self.mean_ring[:idx]])
        win = np.hanning(self.ring_len)
        norm = float(np.sum(win * win)) + 1e-12
        s0 = (sig - sig.mean()) * win
        psd = (np.abs(np.fft.rfft(s0)) ** 2) / norm
        freqs = np.fft.rfftfreq(self.ring_len, d=1.0 / self.fps)
        return {
            "fps": self.fps,
            "n_samples": self.ring_len,
            "freqs_hz": _round_list(freqs, 4),
            "global_ir_psd": _round_list(psd, 7),
        }

    def stop(self) -> None:
        if self.proc is not None:
            try:
                self.proc.terminate()
                self.proc.wait(timeout=2.0)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=2.0)
            except OSError:
                pass
        if self.thread is not None and self.thread.is_alive():
            self.thread.join(timeout=2.0)


class AcousticArrayWorker:
    """In-memory 4-channel 48 kHz passive DMIC array reducer (zero raw audio)."""

    def __init__(self, device: str, stop_event: threading.Event) -> None:
        self.device = device
        self.stop_event = stop_event
        self.lock = threading.Lock()
        self.proc: subprocess.Popen[bytes] | None = None
        self.thread: threading.Thread | None = None
        self.ring = np.zeros((MIC_RING_SAMPLES, MIC_CHANNELS), dtype=np.float32)
        self.write_pos = 0
        self.total_samples = 0
        self.error: str | None = None

    def start(self) -> None:
        cmd = [
            "parecord",
            "--raw",
            "--format=s32le",
            f"--rate={MIC_SAMPLE_RATE}",
            f"--channels={MIC_CHANNELS}",
            "-d",
            self.device,
        ]
        self.proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=MIC_CHUNK_SAMPLES * MIC_CHANNELS * 4 * 2,
        )
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def _run(self) -> None:
        chunk_bytes = MIC_CHUNK_SAMPLES * MIC_CHANNELS * 4
        stdout = self.proc.stdout if self.proc is not None else None
        if stdout is None:
            return
        scale = np.float32(1.0 / 2147483648.0)
        while not self.stop_event.is_set():
            buf = stdout.read(chunk_bytes)
            if len(buf) < chunk_bytes:
                if not self.stop_event.is_set():
                    self.error = f"short_read:{len(buf)}"
                break
            block = (
                np.frombuffer(buf, dtype="<i4")
                .reshape(MIC_CHUNK_SAMPLES, MIC_CHANNELS)
                .astype(np.float32)
                * scale
            )
            with self.lock:
                end = self.write_pos + MIC_CHUNK_SAMPLES
                if end <= MIC_RING_SAMPLES:
                    self.ring[self.write_pos : end] = block
                else:
                    first = MIC_RING_SAMPLES - self.write_pos
                    self.ring[self.write_pos :] = block[:first]
                    self.ring[: MIC_CHUNK_SAMPLES - first] = block[first:]
                self.write_pos = end % MIC_RING_SAMPLES
                self.total_samples += MIC_CHUNK_SAMPLES

    def _copy_latest(self, n_samples: int) -> np.ndarray | None:
        with self.lock:
            if self.total_samples < n_samples:
                return None
            end = self.write_pos
            start = (end - n_samples) % MIC_RING_SAMPLES
            if start < end:
                return self.ring[start:end].copy()
            return np.concatenate(
                [self.ring[start:], self.ring[:end]], axis=0
            ).copy()

    def snapshot_1hz(self) -> tuple[dict[str, Any] | None, dict[str, Any] | None]:
        """Return (1-second numeric invariants, optional anonymous transient decay)."""
        block = self._copy_latest(MIC_SAMPLE_RATE)
        if block is None:
            return None, None
        x = block.astype(np.float64)
        x -= x.mean(axis=0, keepdims=True)
        rms = np.sqrt(np.mean(x * x, axis=0))
        peak = np.max(np.abs(x), axis=0)
        active = [bool(r > 1e-9) for r in rms]
        act_idx = [i for i, a in enumerate(active) if a]

        # Safe 4x4 zero-lag correlation matrix (zero for dead/silent channels)
        corr = np.zeros((MIC_CHANNELS, MIC_CHANNELS), dtype=np.float64)
        for i in range(MIC_CHANNELS):
            for j in range(MIC_CHANNELS):
                if rms[i] > 1e-12 and rms[j] > 1e-12:
                    corr[i, j] = float(
                        np.mean(x[:, i] * x[:, j]) / (rms[i] * rms[j])
                    )

        # Active submatrix eigenvalues of covariance
        act_cov_eigs: list[float] = []
        if act_idx:
            xa = x[:, act_idx]
            cov_a = (xa.T @ xa) / float(xa.shape[0])
            ev = np.linalg.eigvalsh(cov_a)[::-1]
            act_cov_eigs = [round(float(v), 10) for v in ev]

        # 1 Hz PSD (df = 1.0 Hz)
        win = np.hanning(MIC_SAMPLE_RATE)
        win_norm = float(np.sum(win * win))
        spec = np.fft.rfft(x * win[:, None], axis=0)
        psd = (np.abs(spec) ** 2) / win_norm  # shape (24001, 4)
        freqs = np.fft.rfftfreq(MIC_SAMPLE_RATE, d=1.0 / MIC_SAMPLE_RATE)
        mean_psd = psd[:, act_idx].mean(axis=1) if act_idx else psd.mean(axis=1)

        band_powers: dict[str, float] = {}
        for name, lo, hi in CANONICAL_AUDIO_BANDS:
            mask = (freqs >= lo) & (freqs < hi)
            band_powers[name] = float(np.sum(mean_psd[mask]))

        # Fan blade-pass band peak (30..600 Hz), both raw and mains-notched
        fan_mask = (freqs >= 30.0) & (freqs <= 600.0)
        fan_freqs = freqs[fan_mask]
        fan_psd = mean_psd[fan_mask]
        i_raw = int(np.argmax(fan_psd))
        fan_peak_raw_hz = float(fan_freqs[i_raw])
        fan_peak_raw_pwr = float(fan_psd[i_raw])

        notch_mask = np.ones_like(fan_freqs, dtype=bool)
        for mh in MAINS_EXCLUSION_HZ:
            notch_mask &= np.abs(fan_freqs - mh) > 2.0
        fan_psd_n = fan_psd[notch_mask]
        fan_freqs_n = fan_freqs[notch_mask]
        i_n = int(np.argmax(fan_psd_n))
        fan_peak_nomains_hz = float(fan_freqs_n[i_n])
        fan_peak_nomains_pwr = float(fan_psd_n[i_n])

        # 5 ms envelope dynamics (200 bins/sec) for Dougong vs viscous damping
        step = MIC_SAMPLE_RATE // 200  # 240 samples = 5 ms
        xa_energy = (
            np.mean(x[:, act_idx] ** 2, axis=1)
            if act_idx
            else np.mean(x ** 2, axis=1)
        )
        env = np.sqrt(xa_energy.reshape(200, step).mean(axis=1))
        env_mean = float(env.mean())
        env_rms = float(np.sqrt(np.mean(env * env))) + 1e-15
        env_max = float(env.max())
        crest = env_max / env_rms
        env_c = env - env_mean
        env_var = float(np.mean(env_c * env_c))
        if env_var > 1e-24:
            kurt = float(np.mean(env_c ** 4) / (env_var * env_var))
        else:
            kurt = 0.0
        acorr: list[float] = []
        for lag_ms in ENV_ACORR_LAGS_MS:
            k = lag_ms // 5
            if env_var > 1e-24 and k < len(env_c):
                val = float(np.mean(env_c[:-k] * env_c[k:]) / env_var)
            else:
                val = 0.0
            acorr.append(round(val, 5))

        transient_rec: dict[str, Any] | None = None
        if crest >= 3.0 and env_max > 0.005:
            pk_idx = int(np.argmax(env))
            # Extract up to 50 bins (250 ms) post-peak envelope decay (anonymous!)
            decay = env[pk_idx : min(len(env), pk_idx + 50)]
            if len(decay) >= 12:
                transient_rec = {
                    "peak_env": round(env_max, 6),
                    "baseline_env": round(float(np.median(env)), 6),
                    "crest_factor": round(crest, 4),
                    "decay_5ms_bins": [round(float(v), 6) for v in decay],
                }

        summary = {
            "total_samples": self.total_samples,
            "rms": [round(float(v), 7) for v in rms],
            "peak": [round(float(v), 6) for v in peak],
            "active_mask": active,
            "corr_4x4": _round_list(corr, 5),
            "active_cov_eigs": act_cov_eigs,
            "band_powers": {k: round(v, 10) for k, v in band_powers.items()},
            "fan_peak_raw_hz": round(fan_peak_raw_hz, 2),
            "fan_peak_raw_pwr": round(fan_peak_raw_pwr, 10),
            "fan_peak_nomains_hz": round(fan_peak_nomains_hz, 2),
            "fan_peak_nomains_pwr": round(fan_peak_nomains_pwr, 10),
            "env_mean": round(env_mean, 7),
            "env_crest": round(crest, 4),
            "env_kurtosis": round(kurt, 4),
            "env_acorr_lags_ms": list(ENV_ACORR_LAGS_MS),
            "env_acorr": acorr,
        }
        return summary, transient_rec

    def snapshot_30s_highres(self) -> dict[str, Any] | None:
        """Compute high-res 4.0s (df=0.25 Hz) 4x4 Hermitian CSDs, top-48 peaks,
        1/6-octave profile, and 500 ms envelope autocorrelation."""
        block = self._copy_latest(MIC_RING_SAMPLES)
        if block is None:
            return None
        x = block.astype(np.float64)
        x -= x.mean(axis=0, keepdims=True)
        rms = np.sqrt(np.mean(x * x, axis=0))
        act_idx = [i for i in range(MIC_CHANNELS) if rms[i] > 1e-9]

        # 1) Full 4.0s Hann FFT (df = 0.25 Hz) for high-res spectral peaks
        n_full = x.shape[0]
        win_full = np.hanning(n_full)
        norm_full = float(np.sum(win_full * win_full))
        X_full = np.fft.rfft(x * win_full[:, None], axis=0)
        freqs_full = np.fft.rfftfreq(n_full, d=1.0 / MIC_SAMPLE_RATE)
        psd_full = (np.abs(X_full) ** 2) / norm_full
        mean_psd_full = (
            psd_full[:, act_idx].mean(axis=1)
            if act_idx
            else psd_full.mean(axis=1)
        )

        # Find local maxima in [20, 8000] Hz
        lo_i = int(np.searchsorted(freqs_full, 20.0))
        hi_i = int(np.searchsorted(freqs_full, 8000.0))
        seg = mean_psd_full[lo_i:hi_i]
        is_peak = np.zeros_like(seg, dtype=bool)
        if len(seg) >= 3:
            is_peak[1:-1] = (seg[1:-1] > seg[:-2]) & (seg[1:-1] >= seg[2:])
        peak_indices = np.where(is_peak)[0] + lo_i
        # Sort descending by power and keep top 64 well-separated peaks (>=0.5 Hz)
        order = peak_indices[np.argsort(mean_psd_full[peak_indices])[::-1]]
        selected: list[int] = []
        for idx in order:
            f_hz = float(freqs_full[idx])
            if all(abs(f_hz - float(freqs_full[p])) >= 0.5 for p in selected):
                selected.append(int(idx))
                if len(selected) >= 48:
                    break

        # 2) Welch segmented 4x4 Hermitian CSD (7 overlapping 1.0s Hann segments,
        #    50% overlap -> full-rank Hermitian matrix with df = 1.0 Hz)
        seg_n = MIC_SAMPLE_RATE  # 1.0 s
        hop = seg_n // 2
        win_w = np.hanning(seg_n)
        norm_w = float(np.sum(win_w * win_w))
        n_segs = (n_full - seg_n) // hop + 1
        freqs_w = np.fft.rfftfreq(seg_n, d=1.0 / MIC_SAMPLE_RATE)
        # Accumulate band-integrated Hermitian CSD matrices
        csd_acc = {
            name: np.zeros((MIC_CHANNELS, MIC_CHANNELS), dtype=np.complex128)
            for name, _, _ in CSD_BANDS
        }
        band_masks = {
            name: (freqs_w >= lo) & (freqs_w < hi)
            for name, lo, hi in CSD_BANDS
        }
        # Also compute bin-by-bin Welch coherence for top-48 peaks (nearest 1 Hz bin)
        psd_w_acc = np.zeros((len(freqs_w), MIC_CHANNELS), dtype=np.float64)
        csd_02_acc = np.zeros(len(freqs_w), dtype=np.complex128)
        csd_03_acc = np.zeros(len(freqs_w), dtype=np.complex128)
        csd_23_acc = np.zeros(len(freqs_w), dtype=np.complex128)

        for s in range(n_segs):
            chunk = x[s * hop : s * hop + seg_n] * win_w[:, None]
            Xw = np.fft.rfft(chunk, axis=0) / math.sqrt(norm_w)
            psd_w_acc += np.abs(Xw) ** 2
            csd_02_acc += Xw[:, 0] * np.conj(Xw[:, 2])
            csd_03_acc += Xw[:, 0] * np.conj(Xw[:, 3])
            csd_23_acc += Xw[:, 2] * np.conj(Xw[:, 3])
            for name, mask in band_masks.items():
                Xb = Xw[mask]  # (k, 4)
                csd_acc[name] += Xb.conj().T @ Xb

        psd_w_acc /= float(n_segs)
        csd_02_acc /= float(n_segs)
        csd_03_acc /= float(n_segs)
        csd_23_acc /= float(n_segs)

        csd_bands_out: dict[str, Any] = {}
        for name, _, _ in CSD_BANDS:
            S = csd_acc[name] / float(n_segs)
            # Enforce exact Hermitian symmetry numerically
            S = 0.5 * (S + S.conj().T)
            ev4 = np.linalg.eigvalsh(S)[::-1]
            ev_act: list[float] = []
            if act_idx:
                Sa = S[np.ix_(act_idx, act_idx)]
                ev_act = [round(float(v), 12) for v in np.linalg.eigvalsh(Sa)[::-1]]
            csd_bands_out[name] = {
                "real_4x4": _round_list(S.real, 10),
                "imag_4x4": _round_list(S.imag, 10),
                "eigs_4x4": [round(float(v), 12) for v in ev4],
                "eigs_active": ev_act,
            }

        def _coh(c_ij: complex, p_i: float, p_j: float) -> float:
            denom = p_i * p_j
            if denom <= 1e-24:
                return 0.0
            return round(float(min(1.0, (abs(c_ij) ** 2) / denom)), 5)

        top_peaks_out = []
        for idx in selected:
            f_hz = float(freqs_full[idx])
            bi = int(min(len(freqs_w) - 1, max(0, round(f_hz))))
            top_peaks_out.append(
                {
                    "freq_hz": round(f_hz, 3),
                    "power_mean": round(float(mean_psd_full[idx]), 12),
                    "ch_powers": [
                        round(float(psd_full[idx, c]), 12)
                        for c in range(MIC_CHANNELS)
                    ],
                    "coh_02": _coh(
                        csd_02_acc[bi], psd_w_acc[bi, 0], psd_w_acc[bi, 2]
                    ),
                    "coh_03": _coh(
                        csd_03_acc[bi], psd_w_acc[bi, 0], psd_w_acc[bi, 3]
                    ),
                    "coh_23": _coh(
                        csd_23_acc[bi], psd_w_acc[bi, 2], psd_w_acc[bi, 3]
                    ),
                }
            )

        # 3) 1/6-octave broadband PSD profile (20 Hz .. 12000 Hz)
        oct_edges = 20.0 * (2.0 ** (np.arange(0, 57) / 6.0))
        oct_centers = []
        oct_powers = []
        for k in range(len(oct_edges) - 1):
            lo_f, hi_f = float(oct_edges[k]), float(oct_edges[k + 1])
            if lo_f >= 12000.0:
                break
            m = (freqs_full >= lo_f) & (freqs_full < hi_f)
            if np.any(m):
                oct_centers.append(round(math.sqrt(lo_f * hi_f), 2))
                oct_powers.append(round(float(np.mean(mean_psd_full[m])), 12))

        # 4) 4.0s envelope autocorrelation (5 ms bins, lags 0..500 ms)
        step = MIC_SAMPLE_RATE // 200  # 240 samples = 5 ms
        xa_e = (
            np.mean(x[:, act_idx] ** 2, axis=1)
            if act_idx
            else np.mean(x ** 2, axis=1)
        )
        env = np.sqrt(xa_e.reshape(n_full // step, step).mean(axis=1))
        ec = env - env.mean()
        ev = float(np.mean(ec * ec))
        acorr_500 = []
        for lag in range(1, 101):  # 5 ms .. 500 ms
            if ev > 1e-24:
                acorr_500.append(round(float(np.mean(ec[:-lag] * ec[lag:]) / ev), 5))
            else:
                acorr_500.append(0.0)

        return {
            "active_channels": act_idx,
            "rms_4s": [round(float(v), 7) for v in rms],
            "csd_bands": csd_bands_out,
            "top48_peaks": top_peaks_out,
            "sixth_octave_hz": oct_centers,
            "sixth_octave_psd": oct_powers,
            "env_acorr_5ms_to_500ms": acorr_500,
        }

    def stop(self) -> None:
        if self.proc is not None:
            try:
                self.proc.terminate()
                self.proc.wait(timeout=2.0)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait(timeout=2.0)
            except OSError:
                pass
        if self.thread is not None and self.thread.is_alive():
            self.thread.join(timeout=2.0)


def _check_video_handles_open() -> int:
    """Count open file descriptors pointing to /dev/video* owned by current user."""
    uid = os.getuid()
    count = 0
    for pid_name in os.listdir("/proc"):
        if not pid_name.isdigit():
            continue
        fd_dir = f"/proc/{pid_name}/fd"
        try:
            st = os.stat(fd_dir)
            if st.st_uid != uid:
                continue
            for fd in os.listdir(fd_dir):
                try:
                    target = os.readlink(os.path.join(fd_dir, fd))
                    if target.startswith("/dev/video"):
                        count += 1
                except OSError:
                    continue
        except OSError:
            continue
    return count


def _count_raw_media_files(out_dir: Path) -> int:
    bad_ext = {
        ".png", ".jpg", ".jpeg", ".bmp", ".ppm", ".pgm", ".webp",
        ".mp4", ".mkv", ".avi", ".mov", ".y4m", ".raw", ".rgb",
        ".wav", ".flac", ".mp3", ".ogg", ".opus", ".pcm", ".s32",
    }
    bad = 0
    for p in out_dir.rglob("*"):
        if p.is_file() and p.suffix.lower() in bad_ext:
            bad += 1
    return bad


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Track S151 passive open-room multi-modal invariant collector"
    )
    parser.add_argument("--out-dir", required=True, help="chmod-0700 cache dir")
    parser.add_argument("--prefix", default="live_", help="Output filename prefix")
    parser.add_argument("--video-vis", default="/dev/video0")
    parser.add_argument("--video-ir", default="/dev/video2")
    parser.add_argument("--vis-fps", type=int, default=30)
    parser.add_argument("--ir-fps", type=int, default=15)
    parser.add_argument("--mic-device", default=MIC_DEVICE_DEFAULT)
    parser.add_argument(
        "--hard-stop-epoch",
        type=int,
        default=ABSOLUTE_HARD_STOP_EPOCH,
        help="Unix epoch hard ceiling (never exceeds ABSOLUTE_HARD_STOP_EPOCH)",
    )
    parser.add_argument(
        "--max-seconds",
        type=float,
        default=3900.0,
        help="Monotonic duration cap in seconds",
    )
    parser.add_argument("--acoustic-interval-s", type=int, default=30)
    parser.add_argument("--flicker-interval-s", type=int, default=60)
    args = parser.parse_args()

    effective_hard_stop = min(int(args.hard_stop_epoch), ABSOLUTE_HARD_STOP_EPOCH)
    now_start = time.time()
    if now_start >= effective_hard_stop:
        print(
            json.dumps(
                {
                    "status": "REFUSED_PAST_HARD_STOP",
                    "now_epoch": now_start,
                    "hard_stop_epoch": effective_hard_stop,
                }
            )
        )
        return 2

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    os.chmod(out_dir, 0o700)

    frames_path = out_dir / f"{args.prefix}frames_1hz.jsonl"
    acoustic_path = out_dir / f"{args.prefix}acoustic_30s.jsonl"
    flicker_path = out_dir / f"{args.prefix}optical_flicker_60s.jsonl"
    transient_path = out_dir / f"{args.prefix}acoustic_transients.jsonl"
    receipt_path = out_dir / f"{args.prefix}collector_receipt.json"

    fan_sensors, temp_sensors = _discover_hwmon_sensors()
    stop_event = threading.Event()

    def _handle_sig(signum: int, _frame: Any) -> None:
        stop_event.set()

    signal.signal(signal.SIGINT, _handle_sig)
    signal.signal(signal.SIGTERM, _handle_sig)

    vis_worker = VisibleCameraWorker(args.video_vis, args.vis_fps, stop_event)
    ir_worker = IrCameraWorker(args.video_ir, args.ir_fps, stop_event)
    mic_worker = AcousticArrayWorker(args.mic_device, stop_event)

    n_frames = 0
    n_acoustic = 0
    n_flicker = 0
    n_transients = 0
    stop_reason = "completed"
    t0_mono = time.monotonic()
    t0_wall = time.time()

    try:
        vis_worker.start()
        ir_worker.start()
        mic_worker.start()
        # Allow 1.5s warm-up for all three pipes to fill first frames/buffer
        warm_end = time.monotonic() + 1.5
        while time.monotonic() < warm_end and not stop_event.is_set():
            if time.time() >= effective_hard_stop:
                stop_reason = "hard_stop_epoch"
                stop_event.set()
                break
            time.sleep(0.05)

        next_tick = time.monotonic()
        with (
            open(frames_path, "w", encoding="utf-8") as fh_frames,
            open(acoustic_path, "w", encoding="utf-8") as fh_ac,
            open(flicker_path, "w", encoding="utf-8") as fh_fl,
            open(transient_path, "w", encoding="utf-8") as fh_tr,
        ):
            while not stop_event.is_set():
                now_wall = time.time()
                elapsed = time.monotonic() - t0_mono
                if now_wall >= effective_hard_stop:
                    stop_reason = "hard_stop_epoch"
                    break
                if elapsed >= args.max_seconds:
                    stop_reason = "max_seconds"
                    break

                rt_ns = time.clock_gettime_ns(time.CLOCK_REALTIME)
                mono_ns = time.clock_gettime_ns(time.CLOCK_MONOTONIC)
                skew_ns = rt_ns - mono_ns

                fans = {k: _safe_read_int(p) for k, p in fan_sensors}
                temps_c = {}
                for k, p in temp_sensors:
                    raw_t = _safe_read_int(p)
                    temps_c[k] = (
                        round(raw_t / 1000.0, 3) if raw_t is not None else None
                    )
                load_1m, cpu_khz = _read_load_and_cpufreq()
                hinge = _read_hinge_angles()
                rf_anon = _read_wireless_anon()

                vis_snap = vis_worker.snapshot_1hz()
                ir_snap = ir_worker.snapshot_1hz()
                mic_snap, tr_rec = mic_worker.snapshot_1hz()

                rec = {
                    "sample_idx": n_frames,
                    "wall_epoch_s": round(now_wall, 3),
                    "mono_elapsed_s": round(elapsed, 3),
                    "clock_realtime_ns": rt_ns,
                    "clock_monotonic_ns": mono_ns,
                    "clock_skew_ns": skew_ns,
                    "m1_visible": vis_snap,
                    "m2_ir": ir_snap,
                    "m3_mic": mic_snap,
                    "m4_fans_rpm": fans,
                    "m4_temps_c": temps_c,
                    "m4_load_1m": load_1m,
                    "m4_cpu_khz": cpu_khz,
                    "m5_hinge_raw": hinge,
                    "m5_rf_anon": rf_anon,
                }
                fh_frames.write(json.dumps(rec, separators=(",", ":")) + "\n")
                n_frames += 1

                if tr_rec is not None:
                    tr_rec["sample_idx"] = n_frames - 1
                    tr_rec["wall_epoch_s"] = round(now_wall, 3)
                    fh_tr.write(json.dumps(tr_rec, separators=(",", ":")) + "\n")
                    n_transients += 1

                if n_frames >= 4 and (
                    n_frames == 4 or (n_frames % args.acoustic_interval_s == 0)
                ):
                    hr = mic_worker.snapshot_30s_highres()
                    if hr is not None:
                        hr["sample_idx"] = n_frames - 1
                        hr["wall_epoch_s"] = round(now_wall, 3)
                        hr["fans_rpm"] = fans
                        fh_ac.write(json.dumps(hr, separators=(",", ":")) + "\n")
                        n_acoustic += 1

                if n_frames >= 5 and (
                    n_frames == 5 or (n_frames % args.flicker_interval_s == 0)
                ):
                    v_fl = vis_worker.snapshot_flicker_psd()
                    i_fl = ir_worker.snapshot_flicker_psd()
                    if v_fl is not None or i_fl is not None:
                        fl_rec = {
                            "sample_idx": n_frames - 1,
                            "wall_epoch_s": round(now_wall, 3),
                            "m1_vis_flicker": v_fl,
                            "m2_ir_flicker": i_fl,
                        }
                        fh_fl.write(
                            json.dumps(fl_rec, separators=(",", ":")) + "\n"
                        )
                        n_flicker += 1

                if n_frames % 15 == 0:
                    fh_frames.flush()
                    fh_ac.flush()
                    fh_fl.flush()
                    fh_tr.flush()

                next_tick += 1.0
                sleep_s = next_tick - time.monotonic()
                if sleep_s > 0.0:
                    # Sleep in small increments to enforce exact hard-stop
                    wake_at = time.monotonic() + sleep_s
                    while time.monotonic() < wake_at and not stop_event.is_set():
                        if time.time() >= effective_hard_stop:
                            stop_reason = "hard_stop_epoch"
                            stop_event.set()
                            break
                        time.sleep(min(0.1, max(0.0, wake_at - time.monotonic())))
                else:
                    next_tick = time.monotonic()
    finally:
        stop_event.set()
        vis_worker.stop()
        ir_worker.stop()
        mic_worker.stop()

    stop_wall = time.time()
    video_handles_after = _check_video_handles_open()
    raw_media_count = _count_raw_media_files(out_dir)

    receipt = {
        "schema": "s151_collector_receipt_v1",
        "prefix": args.prefix,
        "start_epoch_s": round(t0_wall, 3),
        "stop_epoch_s": round(stop_wall, 3),
        "duration_s": round(stop_wall - t0_wall, 3),
        "hard_stop_epoch_s": effective_hard_stop,
        "stopped_before_hard_stop": bool(stop_wall <= effective_hard_stop + 2.0),
        "stop_reason": stop_reason,
        "n_frames_1hz": n_frames,
        "n_acoustic_30s": n_acoustic,
        "n_flicker_60s": n_flicker,
        "n_transients": n_transients,
        "vis_frames_total": vis_worker.frames_seen,
        "ir_frames_total": ir_worker.frames_seen,
        "mic_samples_total": mic_worker.total_samples,
        "vis_error": vis_worker.error,
        "ir_error": ir_worker.error,
        "mic_error": mic_worker.error,
        "video_handles_after_close": video_handles_after,
        "raw_media_files_count": raw_media_count,
        "passive_zero_output_enforced": True,
        "zero_power_energy_reads": True,
        "zero_ssid_mac_reads": True,
        "fan_sensors_discovered": [k for k, _ in fan_sensors],
        "temp_sensors_discovered": [k for k, _ in temp_sensors],
    }
    with open(receipt_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
    print(json.dumps(receipt, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
