#!/usr/bin/env python3
"""Track S113 Phase E-2: CPU-VRM vs RTX 3080 GPU-VRM Spatial Triangulation & Intermodulation.

Hard UTC shutoff: 2026-11-25T14:43:20Z (epoch 1795617800.0; 40s before 14:44:00Z deadline).
Runs inside `mlos gpu-lease --mode train`, closes all video/audio/CUDA handles in finally:,
restores /dev/video0 defaults (including gamma=300, gain=64), stores raw A/V strictly in
local_raw_av/ (0600), and has zero bare assert statements.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

import numpy as np
import torch

TRACK_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(TRACK_DIR))
import s113_capture as cap  # noqa: E402

# Extra-strict shutoff for E2: 2026-11-25T14:43:20Z
E2_DEADLINE = 1795617800.0
cap.DEADLINE_EPOCH = E2_DEADLINE


def _check_e2_deadline(margin_s: float = 5.0) -> None:
    rem = E2_DEADLINE - time.time()
    if rem <= margin_s:
        raise RuntimeError(f"Phase E-2 hard deadline reached (rem={rem:.1f}s)")


def _sleep_until_mono(target: float) -> None:
    now = time.monotonic()
    if target <= now:
        return
    rem = target - now
    if rem > 0.0005:
        time.sleep(rem - 0.0003)
    while time.monotonic() < target:
        pass


class GPUPulser:
    """Precision CUDA FP16 Tensor-Core square-wave power modulator with CLOCK_MONOTONIC edge log."""

    def __init__(self) -> None:
        if not torch.cuda.is_available():
            raise RuntimeError("CUDA not available for Phase E-2 GPU triangulation")
        self.device = torch.device("cuda:0")
        self.a_big = torch.randn((2048, 2048), dtype=torch.float16, device=self.device)
        self.b_big = torch.randn((2048, 2048), dtype=torch.float16, device=self.device)
        self.c_big = torch.empty((2048, 2048), dtype=torch.float16, device=self.device)
        self.a_med = torch.randn((1024, 1024), dtype=torch.float16, device=self.device)
        self.b_med = torch.randn((1024, 1024), dtype=torch.float16, device=self.device)
        self.c_med = torch.empty((1024, 1024), dtype=torch.float16, device=self.device)
        # Warm up cuBLAS once
        torch.mm(self.a_big, self.b_big, out=self.c_big)
        torch.mm(self.a_med, self.b_med, out=self.c_med)
        torch.cuda.synchronize()

    def pulse(self, freq_hz: float, dur_s: float) -> tuple[float, float, list[tuple[float, int]]]:
        _check_e2_deadline(dur_s + 5.0)
        half_p = 0.5 / freq_hz
        n_half = int(round(dur_s / half_p))
        use_med = freq_hz >= 800.0
        A = self.a_med if use_med else self.a_big
        B = self.b_med if use_med else self.b_big
        C = self.c_med if use_med else self.c_big
        log_stride = max(1, int(freq_hz / 2.0)) if freq_hz > 200.0 else 1
        edges: list[tuple[float, int]] = []
        t0 = time.monotonic()
        for k in range(n_half):
            if time.time() >= E2_DEADLINE - 2.0:
                break
            state = 1 if (k % 2 == 0) else 0
            seg_start = t0 + k * half_p
            seg_end = t0 + (k + 1) * half_p
            _sleep_until_mono(seg_start)
            te = time.monotonic()
            if k < 64 or (k % log_stride == 0) or k == n_half - 1:
                edges.append((te, state))
            if state == 1:
                # Burn FP16 Tensor Cores until 80 us before OFF edge
                burn_end = seg_end - (0.00008 if use_med else 0.00018)
                while time.monotonic() < burn_end:
                    torch.mm(A, B, out=C)
                    torch.cuda.synchronize()
            else:
                _sleep_until_mono(seg_end)
        torch.cuda.synchronize()
        t1 = time.monotonic()
        edges.append((t1, 0))
        return t0, t1, edges

    def close(self) -> None:
        del self.a_big, self.b_big, self.c_big, self.a_med, self.b_med, self.c_med
        torch.cuda.empty_cache()


def _run_dual(
    gpu: GPUPulser,
    cpu_freq_hz: float,
    gpu_freq_hz: float,
    dur_s: float,
) -> tuple[float, float, list[tuple[float, int]], list[tuple[float, int]]]:
    cpu_res: dict[str, Any] = {}

    def _cpu_worker() -> None:
        t0c, t1c, ec = cap.run_stimulus(4, "PRIME_SQ", f"{cpu_freq_hz:.1f}", f"{dur_s:.1f}")
        cpu_res["t0"] = t0c
        cpu_res["t1"] = t1c
        cpu_res["edges"] = ec

    th = threading.Thread(target=_cpu_worker)
    th.start()
    t0g, t1g, eg = gpu.pulse(gpu_freq_hz, dur_s)
    th.join(timeout=dur_s + 15.0)
    t0 = min(t0g, float(cpu_res.get("t0", t0g)))
    t1 = max(t1g, float(cpu_res.get("t1", t1g)))
    return t0, t1, cpu_res.get("edges", []), eg


def run_phase_e2() -> None:
    cap._secure_dirs()
    _check_e2_deadline(220.0)
    print(f"[PHASE E-2] Starting at {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} (rem={E2_DEADLINE-time.time():.1f}s)...", flush=True)
    gpu = GPUPulser()
    e2a_blocks: list[dict[str, Any]] = []
    e2a_edges: list[dict[str, Any]] = []
    e2b_blocks: list[dict[str, Any]] = []
    e2b_edges: list[dict[str, Any]] = []

    try:
        # ================= E2a (~100 s): CPU vs GPU Triangulation & Intermodulation =================
        print("  [E2a] Starting 4-ch DMIC + 100 Hz RAPL + nvidia-smi (CPU vs GPU triangulation)...", flush=True)
        audio_a = cap.DMICRecorder(cap.RAW_DIR / "phase_e2a_dmic.s32le")
        poller_a = cap.TelemetryPoller(rate_hz=100.0)
        try:
            poller_a.start()
            audio_a.start()
            time.sleep(0.5)
            # 1) IDLE 12 s
            t0, t1, _ = cap.run_stimulus(1, "IDLE", "12.0")
            e2a_blocks.append({"block_id": 0, "label": "IDLE_START", "cpu_hz": 0.0, "gpu_hz": 0.0, "t0_mono_s": t0, "t1_mono_s": t1})
            print(f"    [E2a] 1/6 IDLE_START dt={t1-t0:.2f}s", flush=True)
            time.sleep(0.2)

            # 2) CPU_ONLY_1009Hz (18 s)
            t0, t1, ec = cap.run_stimulus(4, "PRIME_SQ", "1009.0", "18.0")
            e2a_blocks.append({"block_id": 1, "label": "CPU_ONLY_1009HZ", "cpu_hz": 1009.0, "gpu_hz": 0.0, "t0_mono_s": t0, "t1_mono_s": t1})
            for te, st in ec[:64]:
                e2a_edges.append({"t_mono_s": te, "block_id": 1, "src": "cpu", "freq_hz": 1009.0, "state": st})
            print(f"    [E2a] 2/6 CPU_ONLY_1009HZ dt={t1-t0:.2f}s", flush=True)
            time.sleep(0.2)

            # 3) GPU_ONLY_1009Hz (18 s) — exact same frequency on RTX 3080 for direct CPU-VRM vs GPU-VRM TDOA/cocycle!
            t0, t1, eg = gpu.pulse(1009.0, 18.0)
            e2a_blocks.append({"block_id": 2, "label": "GPU_ONLY_1009HZ", "cpu_hz": 0.0, "gpu_hz": 1009.0, "t0_mono_s": t0, "t1_mono_s": t1})
            for te, st in eg[:64]:
                e2a_edges.append({"t_mono_s": te, "block_id": 2, "src": "gpu", "freq_hz": 1009.0, "state": st})
            print(f"    [E2a] 3/6 GPU_ONLY_1009HZ dt={t1-t0:.2f}s gpu_w={poller_a._gpu_w:.1f}W", flush=True)
            time.sleep(0.2)

            # 4) DUAL_CPU_1009Hz_PLUS_GPU_317Hz (22 s) — non-linear intermodulation 1009 +- 317 = {692, 1326} Hz!
            t0, t1, ec, eg = _run_dual(gpu, 1009.0, 317.0, 22.0)
            e2a_blocks.append({"block_id": 3, "label": "DUAL_CPU1009_GPU317", "cpu_hz": 1009.0, "gpu_hz": 317.0, "t0_mono_s": t0, "t1_mono_s": t1})
            for te, st in ec[:32]:
                e2a_edges.append({"t_mono_s": te, "block_id": 3, "src": "cpu", "freq_hz": 1009.0, "state": st})
            for te, st in eg[:32]:
                e2a_edges.append({"t_mono_s": te, "block_id": 3, "src": "gpu", "freq_hz": 317.0, "state": st})
            print(f"    [E2a] 4/6 DUAL_CPU1009_GPU317 dt={t1-t0:.2f}s gpu_w={poller_a._gpu_w:.1f}W", flush=True)
            time.sleep(0.2)

            # 5) GPU_ONLY_317Hz (18 s)
            t0, t1, eg = gpu.pulse(317.0, 18.0)
            e2a_blocks.append({"block_id": 4, "label": "GPU_ONLY_317HZ", "cpu_hz": 0.0, "gpu_hz": 317.0, "t0_mono_s": t0, "t1_mono_s": t1})
            for te, st in eg[:64]:
                e2a_edges.append({"t_mono_s": te, "block_id": 4, "src": "gpu", "freq_hz": 317.0, "state": st})
            print(f"    [E2a] 5/6 GPU_ONLY_317HZ dt={t1-t0:.2f}s gpu_w={poller_a._gpu_w:.1f}W", flush=True)
            time.sleep(0.2)

            # 6) IDLE 12 s
            t0, t1, _ = cap.run_stimulus(1, "IDLE", "12.0")
            e2a_blocks.append({"block_id": 5, "label": "IDLE_END", "cpu_hz": 0.0, "gpu_hz": 0.0, "t0_mono_s": t0, "t1_mono_s": t1})
            print(f"    [E2a] 6/6 IDLE_END dt={t1-t0:.2f}s", flush=True)
            time.sleep(0.4)
        finally:
            audio_a.stop()
            poller_a.stop()
        poller_a.save_npz(cap.DATA_DIR / "phase_e2a_telemetry.npz")

        # ================= E2b (~90 s): ~75W GPU+CPU All-3-Sensor (DMIC + IR + Linear RGB) =================
        _check_e2_deadline(105.0)
        print("  [E2b] Starting All-3-Sensor (4ch DMIC + IR + Linear gamma=100 RGB) 75W GPU/CPU capture...", flush=True)
        audio_b = cap.DMICRecorder(cap.RAW_DIR / "phase_e2b_dmic.s32le")
        poller_b = cap.TelemetryPoller(rate_hz=100.0)
        rgb_b = cap.PipeVideoCapture("/dev/video0", "yuyv422", 640, 480, 2, cap.RAW_DIR / "phase_e2b_rgb.yuyv")
        ir_b = cap.PipeVideoCapture("/dev/video2", "gray", 640, 360, 1, cap.RAW_DIR / "phase_e2b_ir.grey")
        try:
            cap.lock_video0_manual(gain=64, exposure=200, gamma=100)
            subprocess.run(
                ["v4l2-ctl", "-d", "/dev/video2", "--set-fmt-video=width=640,height=360,pixelformat=GREY", "--set-parm=30"],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=5,
            )
            poller_b.start()
            audio_b.start()
            rgb_b.start()
            ir_b.start()
            time.sleep(0.8)

            # 1) 20 s IDLE
            t0, t1, _ = cap.run_stimulus(1, "IDLE", "20.0")
            e2b_blocks.append({"block_id": 0, "label": "IDLE_1", "cpu_hz": 0.0, "gpu_hz": 0.0, "t0_mono_s": t0, "t1_mono_s": t1})
            print(f"    [E2b] 1/4 IDLE_1 rgb_f={len(rgb_b.t_mono)} ir_f={len(ir_b.t_mono)}", flush=True)
            time.sleep(0.2)

            # 2) 25 s GPU_PULSED_97Hz
            t0, t1, eg = gpu.pulse(97.0, 25.0)
            e2b_blocks.append({"block_id": 1, "label": "GPU_PULSED_97HZ", "cpu_hz": 0.0, "gpu_hz": 97.0, "t0_mono_s": t0, "t1_mono_s": t1})
            for te, st in eg[:64]:
                e2b_edges.append({"t_mono_s": te, "block_id": 1, "src": "gpu", "freq_hz": 97.0, "state": st})
            print(f"    [E2b] 2/4 GPU_PULSED_97HZ rgb_f={len(rgb_b.t_mono)} ir_f={len(ir_b.t_mono)} gpu_w={poller_b._gpu_w:.1f}W", flush=True)
            time.sleep(0.2)

            # 3) 25 s DUAL_CPU_317Hz_GPU_97Hz (intermod 317 +- 97 = {220, 414} Hz!)
            t0, t1, ec, eg = _run_dual(gpu, 317.0, 97.0, 25.0)
            e2b_blocks.append({"block_id": 2, "label": "DUAL_CPU317_GPU97", "cpu_hz": 317.0, "gpu_hz": 97.0, "t0_mono_s": t0, "t1_mono_s": t1})
            for te, st in ec[:32]:
                e2b_edges.append({"t_mono_s": te, "block_id": 2, "src": "cpu", "freq_hz": 317.0, "state": st})
            for te, st in eg[:32]:
                e2b_edges.append({"t_mono_s": te, "block_id": 2, "src": "gpu", "freq_hz": 97.0, "state": st})
            print(f"    [E2b] 3/4 DUAL_CPU317_GPU97 rgb_f={len(rgb_b.t_mono)} ir_f={len(ir_b.t_mono)} gpu_w={poller_b._gpu_w:.1f}W", flush=True)
            time.sleep(0.2)

            # 4) 20 s IDLE
            t0, t1, _ = cap.run_stimulus(1, "IDLE", "20.0")
            e2b_blocks.append({"block_id": 3, "label": "IDLE_2", "cpu_hz": 0.0, "gpu_hz": 0.0, "t0_mono_s": t0, "t1_mono_s": t1})
            print(f"    [E2b] 4/4 IDLE_2 rgb_f={len(rgb_b.t_mono)} ir_f={len(ir_b.t_mono)}", flush=True)
            time.sleep(0.4)
        finally:
            rgb_b.stop()
            ir_b.stop()
            audio_b.stop()
            poller_b.stop()
            cap.restore_video0_defaults()

        poller_b.save_npz(cap.DATA_DIR / "phase_e2b_telemetry.npz")
        ir_rm = np.stack(ir_b.row_means, axis=0) if ir_b.row_means else np.zeros((0, 360), dtype=np.float32)
        ir_rs = np.stack(ir_b.row_stds, axis=0) if ir_b.row_stds else np.zeros((0, 360), dtype=np.float32)
        ir_tm = np.array(ir_b.t_mono, dtype=np.float64)
        ir_fm = np.array(ir_b.frame_means, dtype=np.float32)
        ir_u = np.ones(len(ir_fm), dtype=bool)
        if len(ir_rm) > 1:
            ir_u[1:] = np.max(np.abs(ir_rm[1:] - ir_rm[:-1]), axis=1) > 1e-4
        ir_on = ir_fm > float(np.median(ir_fm)) if len(ir_fm) else np.zeros(0, dtype=bool)
        rgb_rm = np.stack(rgb_b.row_means, axis=0) if rgb_b.row_means else np.zeros((0, 480), dtype=np.float32)
        rgb_rs = np.stack(rgb_b.row_stds, axis=0) if rgb_b.row_stds else np.zeros((0, 480), dtype=np.float32)
        rgb_tm = np.array(rgb_b.t_mono, dtype=np.float64)
        rgb_fm = np.array(rgb_b.frame_means, dtype=np.float32)

        np.savez_compressed(
            cap.DATA_DIR / "phase_e2b_rows.npz",
            ir_row_means=ir_rm, ir_row_stds=ir_rs, ir_t_mono_s=ir_tm,
            ir_frame_means=ir_fm, ir_is_unique=ir_u, ir_is_led_on=ir_on,
            rgb_row_means=rgb_rm, rgb_row_stds=rgb_rs, rgb_t_mono_s=rgb_tm,
            rgb_frame_means=rgb_fm,
        )

        # Compute per-block GPU/CPU power summaries directly in manifest
        tel_a_t = np.array([r["t_mono_s"] for r in poller_a.records], dtype=np.float64)
        tel_a_gpu = np.array([r["gpu_w"] for r in poller_a.records], dtype=np.float64)
        tel_a_pkg = np.array([r["pkg_w"] for r in poller_a.records], dtype=np.float64)
        for b in e2a_blocks:
            m = (tel_a_t >= b["t0_mono_s"] + 0.5) & (tel_a_t <= b["t1_mono_s"] - 0.5)
            b["mean_gpu_w"] = round(float(np.nanmean(tel_a_gpu[m])), 2) if np.any(m) else 0.0
            b["mean_pkg_w"] = round(float(np.nanmean(tel_a_pkg[m])), 2) if np.any(m) else 0.0

        tel_b_t = np.array([r["t_mono_s"] for r in poller_b.records], dtype=np.float64)
        tel_b_gpu = np.array([r["gpu_w"] for r in poller_b.records], dtype=np.float64)
        tel_b_pkg = np.array([r["pkg_w"] for r in poller_b.records], dtype=np.float64)
        for b in e2b_blocks:
            m = (tel_b_t >= b["t0_mono_s"] + 0.5) & (tel_b_t <= b["t1_mono_s"] - 0.5)
            b["mean_gpu_w"] = round(float(np.nanmean(tel_b_gpu[m])), 2) if np.any(m) else 0.0
            b["mean_pkg_w"] = round(float(np.nanmean(tel_b_pkg[m])), 2) if np.any(m) else 0.0

        manifest = {
            "phase": "E2",
            "prereg": "PREREG-S113",
            "utc_done": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "e2a": {
                "audio_raw_path": "local_raw_av/phase_e2a_dmic.s32le",
                "sample_rate_hz": 48000, "channels": 4, "dtype": "int32",
                "n_samples": audio_a.n_samples,
                "audio_rms_per_ch": audio_a.rms_per_ch,
                "audio_start_mono_s": audio_a.t_start_mono,
                "audio_end_mono_s": audio_a.t_end_mono,
                "telemetry_npz": "data/phase_e2a_telemetry.npz",
                "blocks": e2a_blocks,
                "stim_events": e2a_edges,
            },
            "e2b": {
                "audio_raw_path": "local_raw_av/phase_e2b_dmic.s32le",
                "rgb_raw_path": "local_raw_av/phase_e2b_rgb.yuyv",
                "ir_raw_path": "local_raw_av/phase_e2b_ir.grey",
                "rows_npz": "data/phase_e2b_rows.npz",
                "telemetry_npz": "data/phase_e2b_telemetry.npz",
                "sample_rate_hz": 48000, "channels": 4, "dtype": "int32",
                "n_samples": audio_b.n_samples,
                "audio_start_mono_s": audio_b.t_start_mono,
                "audio_end_mono_s": audio_b.t_end_mono,
                "rgb_config": {"w": 640, "h": 480, "fps": 30.0, "gain": 64, "exposure": 200, "gamma": 100, "power_line_frequency": 0},
                "rgb_frames": int(len(rgb_tm)),
                "ir_frames": int(len(ir_tm)),
                "ir_unique_frames": int(ir_u.sum()),
                "rgb_mean_dn": round(float(rgb_fm.mean()), 3) if len(rgb_fm) else 0.0,
                "blocks": e2b_blocks,
                "stim_events": e2b_edges,
            },
        }
        (TRACK_DIR / "phase_e2_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        print(f"[PHASE E-2 DONE] utc={manifest['utc_done']} e2a_s={audio_a.n_samples/48000:.2f}s e2b_rgb={len(rgb_tm)} e2b_ir={len(ir_tm)}", flush=True)
    finally:
        gpu.close()
        cap.restore_video0_defaults()


if __name__ == "__main__":
    run_phase_e2()
