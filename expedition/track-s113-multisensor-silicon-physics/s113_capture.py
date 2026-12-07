#!/usr/bin/env python3
"""Live synchronized multi-sensor capture driver for Track S113 (PREREG-S113).

Hardware & safety guarantees:
- Hard UTC shutoff deadline: 2026-11-25T14:44:00Z (epoch 1795617840). Every loop checks
  time.time() < DEADLINE_EPOCH and closes all audio/video FDs cleanly via try/finally.
- Always restores /dev/video0 controls (auto_exposure=3, exposure_dynamic_framerate=1,
  white_balance_automatic=1, power_line_frequency=2, gain=64) in finally:.
- Zero GPU execution / zero CUDA / zero speaker output; passive nvidia-smi telemetry only.
- All raw A/V files stored strictly in local_raw_av/ (dir 0700, files 0600).
- Zero bare assert statements.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import random
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

import numpy as np

# Hard UTC shutoff: 2026-11-25T14:44:00Z (2m52s before 14:46:52Z authorization end)
DEADLINE_EPOCH = 1795617840.0
TRACK_DIR = Path(__file__).resolve().parent
RAW_DIR = TRACK_DIR / "local_raw_av"
DATA_DIR = TRACK_DIR / "data"
STIM_BIN = TRACK_DIR / "s113_stimulus"
DMIC_TARGET = "alsa_input.pci-0000_00_1f.3-platform-skl_hda_dsp_generic.HiFi__Mic1__source"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"S113 capture guard failed: {msg}")


def _check_deadline(margin_s: float = 5.0) -> None:
    rem = DEADLINE_EPOCH - time.time()
    if rem <= margin_s:
        raise RuntimeError(f"Hard UTC deadline reached (remaining={rem:.1f}s <= {margin_s:.1f}s)")


def _secure_dirs() -> None:
    RAW_DIR.mkdir(parents=True, exist_ok=True)
    os.chmod(RAW_DIR, 0o700)
    DATA_DIR.mkdir(parents=True, exist_ok=True)


def _chmod_raw(p: Path) -> None:
    if p.exists():
        os.chmod(p, 0o600)


def _read_int(path: str, default: int = -1) -> int:
    try:
        return int(Path(path).read_text(encoding="utf-8").strip())
    except OSError:
        return default
    except ValueError:
        return default


def _discover_hwmon() -> dict[str, str]:
    found: dict[str, str] = {}
    base = Path("/sys/class/hwmon")
    if not base.exists():
        return found
    for d in sorted(base.iterdir()):
        nm_p = d / "name"
        if not nm_p.exists():
            continue
        nm = nm_p.read_text(encoding="utf-8").strip()
        if nm == "asus":
            found["fan_cpu"] = str(d / "fan1_input")
            found["fan_gpu"] = str(d / "fan2_input")
        elif nm == "coretemp":
            found["temp_pkg"] = str(d / "temp1_input")
        elif nm == "nvme":
            found["temp_nvme"] = str(d / "temp1_input")
        elif nm == "iwlwifi_1":
            found["temp_wifi"] = str(d / "temp1_input")
    return found


def restore_video0_defaults() -> None:
    """Unconditionally restore /dev/video0 to normal auto-exposure/WB/60Hz defaults."""
    try:
        subprocess.run(
            [
                "v4l2-ctl", "-d", "/dev/video0",
                "-c", "auto_exposure=3",
                "-c", "exposure_dynamic_framerate=1",
                "-c", "white_balance_automatic=1",
                "-c", "power_line_frequency=2",
                "-c", "gain=64",
                "-c", "gamma=300",
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=5,
            check=False,
        )
    except Exception:
        pass


def lock_video0_manual(gain: int = 16, exposure: int = 166, gamma: int = 300) -> None:
    _check_deadline(10.0)
    subprocess.run(
        ["v4l2-ctl", "-d", "/dev/video0", "--set-fmt-video=width=640,height=480,pixelformat=YUYV", "--set-parm=30"],
        check=True,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        timeout=5,
    )
    subprocess.run(
        [
            "v4l2-ctl", "-d", "/dev/video0",
            "-c", "auto_exposure=1",
            "-c", "exposure_dynamic_framerate=0",
            "-c", "white_balance_automatic=0",
            "-c", "power_line_frequency=0",
            "-c", f"gamma={int(gamma)}",
            "-c", f"gain={int(gain)}",
            "-c", f"exposure_time_absolute={int(exposure)}",
        ],
        check=True,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        timeout=5,
    )


class TelemetryPoller:
    """100 Hz sysfs RAPL/hwmon/BAT0/IIO poller + 1 Hz passive read-only nvidia-smi."""

    RAPL_PATHS = {
        "pkg": ("/sys/class/powercap/intel-rapl/intel-rapl:0/energy_uj",
                "/sys/class/powercap/intel-rapl/intel-rapl:0/max_energy_range_uj"),
        "core": ("/sys/class/powercap/intel-rapl/intel-rapl:0/intel-rapl:0:0/energy_uj",
                 "/sys/class/powercap/intel-rapl/intel-rapl:0/intel-rapl:0:0/max_energy_range_uj"),
        "uncore": ("/sys/class/powercap/intel-rapl/intel-rapl:0/intel-rapl:0:1/energy_uj",
                   "/sys/class/powercap/intel-rapl/intel-rapl:0/intel-rapl:0:1/max_energy_range_uj"),
        "psys": ("/sys/class/powercap/intel-rapl/intel-rapl:1/energy_uj",
                 "/sys/class/powercap/intel-rapl/intel-rapl:1/max_energy_range_uj"),
    }

    def __init__(self, rate_hz: float = 100.0) -> None:
        self.dt = 1.0 / rate_hz
        self.hw = _discover_hwmon()
        self.max_uj = {k: _read_int(mp, 262143328850) for k, (_, mp) in self.RAPL_PATHS.items()}
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self._gpu_thread: threading.Thread | None = None
        self._gpu_w = float("nan")
        self._gpu_temp = float("nan")
        self.records: list[dict[str, float]] = []

    def _gpu_loop(self) -> None:
        while not self._stop.is_set() and time.time() < DEADLINE_EPOCH:
            try:
                p = subprocess.run(
                    ["nvidia-smi", "--query-gpu=power.draw,temperature.gpu", "--format=csv,noheader,nounits"],
                    capture_output=True,
                    text=True,
                    timeout=2,
                    check=False,
                )
                if p.returncode == 0 and p.stdout.strip():
                    parts = [x.strip() for x in p.stdout.strip().splitlines()[0].split(",")]
                    if len(parts) >= 2:
                        self._gpu_w = float(parts[0])
                        self._gpu_temp = float(parts[1])
            except Exception:
                pass
            self._stop.wait(1.0)

    def _poll_loop(self) -> None:
        prev_t = time.monotonic()
        prev_e = {k: _read_int(ep, 0) for k, (ep, _) in self.RAPL_PATHS.items()}
        slow_counter = 0
        fan_cpu = _read_int(self.hw.get("fan_cpu", ""), -1)
        fan_gpu = _read_int(self.hw.get("fan_gpu", ""), -1)
        temp_pkg = _read_int(self.hw.get("temp_pkg", ""), -1000) / 1000.0
        temp_nvme = _read_int(self.hw.get("temp_nvme", ""), -1000) / 1000.0
        temp_wifi = _read_int(self.hw.get("temp_wifi", ""), -1000) / 1000.0
        bat_v = _read_int("/sys/class/power_supply/BAT0/voltage_now", -1) / 1e6
        hinge = _read_int("/sys/bus/iio/devices/iio:device0/in_angl0_raw", 0)
        screen = _read_int("/sys/bus/iio/devices/iio:device0/in_angl1_raw", 0)
        kb = _read_int("/sys/bus/iio/devices/iio:device0/in_angl2_raw", 0)

        next_t = prev_t + self.dt
        while not self._stop.is_set() and time.time() < DEADLINE_EPOCH:
            now = time.monotonic()
            rem = next_t - now
            if rem > 0.0:
                time.sleep(rem)
            t_cur = time.monotonic()
            dt = max(t_cur - prev_t, 1e-6)
            cur_e = {k: _read_int(ep, prev_e[k]) for k, (ep, _) in self.RAPL_PATHS.items()}
            watts: dict[str, float] = {}
            for k in self.RAPL_PATHS:
                de = cur_e[k] - prev_e[k]
                if de < 0:
                    de += self.max_uj[k]
                watts[k] = (de * 1e-6) / dt
            prev_t = t_cur
            prev_e = cur_e

            slow_counter += 1
            if slow_counter % 10 == 0:  # 10 Hz for fans/temps/BAT/IIO
                fan_cpu = _read_int(self.hw.get("fan_cpu", ""), fan_cpu)
                fan_gpu = _read_int(self.hw.get("fan_gpu", ""), fan_gpu)
                temp_pkg = _read_int(self.hw.get("temp_pkg", ""), int(temp_pkg * 1000)) / 1000.0
                temp_nvme = _read_int(self.hw.get("temp_nvme", ""), int(temp_nvme * 1000)) / 1000.0
                temp_wifi = _read_int(self.hw.get("temp_wifi", ""), int(temp_wifi * 1000)) / 1000.0
                bat_v = _read_int("/sys/class/power_supply/BAT0/voltage_now", int(bat_v * 1e6)) / 1e6
                hinge = _read_int("/sys/bus/iio/devices/iio:device0/in_angl0_raw", hinge)
                screen = _read_int("/sys/bus/iio/devices/iio:device0/in_angl1_raw", screen)
                kb = _read_int("/sys/bus/iio/devices/iio:device0/in_angl2_raw", kb)

            self.records.append({
                "t_mono_s": t_cur,
                "pkg_w": watts["pkg"],
                "core_w": watts["core"],
                "uncore_w": watts["uncore"],
                "psys_w": watts["psys"],
                "dark_w": watts["psys"] - watts["pkg"],
                "cpu_fan_rpm": float(fan_cpu),
                "gpu_fan_rpm": float(fan_gpu),
                "temp_c": float(temp_pkg),
                "nvme_temp_c": float(temp_nvme),
                "wifi_temp_c": float(temp_wifi),
                "bat_v": float(bat_v),
                "hinge_raw": float(hinge),
                "screen_raw": float(screen),
                "kb_raw": float(kb),
                "gpu_w": float(self._gpu_w),
                "gpu_temp_c": float(self._gpu_temp),
            })
            next_t += self.dt
            if next_t < t_cur:
                next_t = t_cur + self.dt

    def start(self) -> None:
        self._stop.clear()
        self._gpu_thread = threading.Thread(target=self._gpu_loop, daemon=True)
        self._thread = threading.Thread(target=self._poll_loop, daemon=True)
        self._gpu_thread.start()
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=3.0)
        if self._gpu_thread is not None:
            self._gpu_thread.join(timeout=3.0)

    def save_npz(self, path: Path) -> None:
        if not self.records:
            return
        keys = list(self.records[0].keys())
        arrays = {k: np.array([r[k] for r in self.records], dtype=np.float64) for k in keys}
        np.savez_compressed(path, **arrays)


class DMICRecorder:
    """4-ch S32_LE 48 kHz PipeWire recorder (pw-record -> stripped raw .s32le, 0600)."""

    def __init__(self, out_s32le: Path) -> None:
        self.out_s32le = out_s32le
        self.tmp_wav = out_s32le.with_suffix(".tmp.wav")
        self.proc: subprocess.Popen[bytes] | None = None
        self.t_start_mono = 0.0
        self.t_end_mono = 0.0
        self.t_start_utc = ""
        self.n_samples = 0
        self.rms_per_ch: list[float] = []

    def start(self) -> None:
        _check_deadline(10.0)
        if self.tmp_wav.exists():
            self.tmp_wav.unlink()
        self.t_start_utc = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        self.t_start_mono = time.monotonic()
        self.proc = subprocess.Popen(
            [
                "pw-record",
                "--target", DMIC_TARGET,
                "--format", "s32",
                "--rate", "48000",
                "--channels", "4",
                str(self.tmp_wav),
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        # Wait briefly until file appears and receives first audio bytes
        deadline_wait = time.monotonic() + 2.0
        while time.monotonic() < deadline_wait:
            if self.tmp_wav.exists() and self.tmp_wav.stat().st_size > 128:
                break
            time.sleep(0.02)

    def stop(self) -> None:
        if self.proc is not None:
            try:
                self.proc.send_signal(signal.SIGINT)
                self.proc.wait(timeout=5.0)
            except Exception:
                try:
                    self.proc.kill()
                    self.proc.wait(timeout=2.0)
                except Exception:
                    pass
            self.t_end_mono = time.monotonic()
            self.proc = None

        if self.tmp_wav.exists():
            _chmod_raw(self.tmp_wav)
            data = self.tmp_wav.read_bytes()
            idx = data.find(b"data")
            raw = data[idx + 8:] if idx >= 0 else data
            n_frames = len(raw) // 16
            raw = raw[: n_frames * 16]
            self.out_s32le.write_bytes(raw)
            _chmod_raw(self.out_s32le)
            self.tmp_wav.unlink()
            self.n_samples = n_frames
            if n_frames > 0:
                arr = np.frombuffer(raw, dtype="<i4").reshape(n_frames, 4)
                self.rms_per_ch = [round(float(np.sqrt(np.mean(arr[:, c].astype(np.float64) ** 2))), 2) for c in range(4)]


class PipeVideoCapture:
    """Streams uncompressed raw video frames from ffmpeg pipe, recording per-frame timestamps and row means."""

    def __init__(self, dev: str, fmt: str, w: int, h: int, bpp: int, raw_out: Path) -> None:
        self.dev = dev
        self.fmt = fmt
        self.w = w
        self.h = h
        self.bpp = bpp
        self.frame_bytes = w * h * bpp
        self.raw_out = raw_out
        self.proc: subprocess.Popen[bytes] | None = None
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None
        self.row_means: list[np.ndarray] = []
        self.row_stds: list[np.ndarray] = []
        self.t_mono: list[float] = []
        self.frame_means: list[float] = []

    def _read_loop(self) -> None:
        assert_proc = self.proc
        if assert_proc is None or assert_proc.stdout is None:
            return
        with self.raw_out.open("wb") as fh:
            _chmod_raw(self.raw_out)
            while not self._stop.is_set() and time.time() < DEADLINE_EPOCH:
                buf = assert_proc.stdout.read(self.frame_bytes)
                if len(buf) < self.frame_bytes:
                    break
                t_now = time.monotonic()
                fh.write(buf)
                if self.bpp == 2:
                    # YUYV 4:2:2 -> extract luminance Y channel [h, w]
                    y = np.frombuffer(buf, dtype=np.uint8).reshape(self.h, self.w, 2)[..., 0]
                else:
                    y = np.frombuffer(buf, dtype=np.uint8).reshape(self.h, self.w)
                yf = y.astype(np.float32)
                self.row_means.append(yf.mean(axis=1))
                self.row_stds.append(yf.std(axis=1))
                self.frame_means.append(float(yf.mean()))
                self.t_mono.append(t_now)

    def start(self) -> None:
        _check_deadline(10.0)
        self._stop.clear()
        self.proc = subprocess.Popen(
            [
                "ffmpeg", "-loglevel", "error",
                "-f", "v4l2", "-input_format", self.fmt,
                "-video_size", f"{self.w}x{self.h}",
                "-framerate", "30",
                "-i", self.dev,
                "-f", "rawvideo", "pipe:1",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
        self._thread = threading.Thread(target=self._read_loop, daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        if self.proc is not None:
            try:
                self.proc.send_signal(signal.SIGINT)
                self.proc.wait(timeout=3.0)
            except Exception:
                try:
                    self.proc.kill()
                    self.proc.wait(timeout=2.0)
                except Exception:
                    pass
            self.proc = None
        if self._thread is not None:
            self._thread.join(timeout=3.0)
        _chmod_raw(self.raw_out)


def run_stimulus(
    n_threads: int,
    mode: str,
    arg1: str,
    arg2: str | None = None,
    cpu_pin: int | None = None,
) -> tuple[float, float, list[tuple[float, int]]]:
    _check_deadline(15.0)
    cmd = []
    if cpu_pin is not None:
        cmd.extend(["taskset", "-c", str(int(cpu_pin))])
    cmd.extend([str(STIM_BIN), str(n_threads), mode, str(arg1)])
    if arg2 is not None:
        cmd.append(str(arg2))
    p = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60)
    t0 = t1 = 0.0
    edges: list[tuple[float, int]] = []
    for line in p.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "START":
            t0 = float(parts[1])
        elif parts[0] == "END":
            t1 = float(parts[1])
        elif parts[0] == "EDGE":
            edges.append((float(parts[1]), int(parts[2])))
    return t0, t1, edges


def run_phase_a() -> None:
    """Phase A: S113-H1 A-B-B-A prime-frequency square waves + PRBS-7 + 4ch DMIC + 100 Hz RAPL."""
    _secure_dirs()
    _check_deadline(220.0)
    print("[PHASE A] Starting 4-ch DMIC + 100 Hz telemetry + A-B-B-A prime carriers + PRBS-7...", flush=True)
    audio = DMICRecorder(RAW_DIR / "phase_a_dmic.s32le")
    poller = TelemetryPoller(rate_hz=100.0)
    schedule = [
        ("IDLE_START", "IDLE", "10.0", None, 0.0),
        ("PRIME_7HZ_A", "PRIME_SQ", "7.0", "10.0", 7.0),
        ("PRIME_23HZ_A", "PRIME_SQ", "23.0", "10.0", 23.0),
        ("PRIME_97HZ_A", "PRIME_SQ", "97.0", "10.0", 97.0),
        ("PRIME_317HZ_A", "PRIME_SQ", "317.0", "10.0", 317.0),
        ("PRIME_1009HZ_A", "PRIME_SQ", "1009.0", "10.0", 1009.0),
        ("PRIME_3001HZ_A", "PRIME_SQ", "3001.0", "10.0", 3001.0),
        ("PRBS7_A", "PRBS7", "10.0", "3", 0.0),
        ("IDLE_MID_1", "IDLE", "10.0", None, 0.0),
        ("IDLE_MID_2", "IDLE", "10.0", None, 0.0),
        ("PRBS7_B", "PRBS7", "10.0", "3", 0.0),
        ("PRIME_3001HZ_B", "PRIME_SQ", "3001.0", "10.0", 3001.0),
        ("PRIME_1009HZ_B", "PRIME_SQ", "1009.0", "10.0", 1009.0),
        ("PRIME_317HZ_B", "PRIME_SQ", "317.0", "10.0", 317.0),
        ("PRIME_97HZ_B", "PRIME_SQ", "97.0", "10.0", 97.0),
        ("PRIME_23HZ_B", "PRIME_SQ", "23.0", "10.0", 23.0),
        ("PRIME_7HZ_B", "PRIME_SQ", "7.0", "10.0", 7.0),
        ("IDLE_END", "IDLE", "10.0", None, 0.0),
    ]
    blocks: list[dict[str, Any]] = []
    stim_events: list[dict[str, Any]] = []
    try:
        poller.start()
        audio.start()
        time.sleep(0.5)
        for bid, (label, mode, a1, a2, fhz) in enumerate(schedule):
            _check_deadline(20.0)
            t0, t1, edges = run_stimulus(4, mode, a1, a2)
            blocks.append({
                "block_id": bid,
                "label": label,
                "kind": mode.lower(),
                "freq_hz": fhz,
                "t0_mono_s": t0,
                "t1_mono_s": t1,
                "n_logged_edges": len(edges),
            })
            for te, st in edges:
                stim_events.append({"t_mono_s": te, "kind": mode.lower(), "freq_hz": fhz, "state": st, "block_id": bid})
            print(f"  [Phase A] {bid+1:2d}/{len(schedule)} {label:15s} dt={t1-t0:.2f}s edges={len(edges)}", flush=True)
            time.sleep(0.25)
        time.sleep(0.5)
    finally:
        audio.stop()
        poller.stop()

    tel_path = DATA_DIR / "phase_a_telemetry.npz"
    poller.save_npz(tel_path)
    # Compact 20 Hz telemetry copy inside JSON for direct convenience + full 100 Hz in NPZ
    manifest = {
        "phase": "A",
        "prereg": "PREREG-S113",
        "audio_raw_path": "local_raw_av/phase_a_dmic.s32le",
        "sample_rate_hz": 48000,
        "channels": 4,
        "dtype": "int32",
        "n_samples": audio.n_samples,
        "audio_duration_s": round(audio.n_samples / 48000.0, 4),
        "audio_rms_per_ch": audio.rms_per_ch,
        "audio_start_mono_s": audio.t_start_mono,
        "audio_end_mono_s": audio.t_end_mono,
        "audio_start_utc": audio.t_start_utc,
        "prbs7_chip_ms": 10.0,
        "prbs7_repeats_per_block": 3,
        "blocks": blocks,
        "stim_events": stim_events,
        "telemetry_npz": "data/phase_a_telemetry.npz",
        "telemetry_rate_hz": 100.0,
        "telemetry_samples": len(poller.records),
        "telemetry": poller.records[::5],
    }
    (TRACK_DIR / "phase_a_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[PHASE A DONE] samples={audio.n_samples} ({audio.n_samples/48000:.2f}s), rms={audio.rms_per_ch}, tel={len(poller.records)}", flush=True)


def run_phase_b() -> None:
    """Phase B: S113-H3 Concurrent 10.8 kHz IR + 14.4 kHz Manual-RGB + 4ch DMIC + RAPL."""
    _secure_dirs()
    _check_deadline(280.0)
    print("[PHASE B] Locking /dev/video0 manual & starting concurrent IR + RGB + 4ch DMIC + RAPL...", flush=True)
    audio = DMICRecorder(RAW_DIR / "phase_b_dmic.s32le")
    poller = TelemetryPoller(rate_hz=100.0)
    rgb = PipeVideoCapture("/dev/video0", "yuyv422", 640, 480, 2, RAW_DIR / "phase_b_rgb.yuyv")
    ir = PipeVideoCapture("/dev/video2", "gray", 640, 360, 1, RAW_DIR / "phase_b_ir.grey")

    schedule = [
        ("IDLE_1", "IDLE", "20.0", None, 0.0),
        ("MOD_23HZ_A", "PRIME_SQ", "23.0", "20.0", 23.0),
        ("MOD_97HZ_A", "PRIME_SQ", "97.0", "20.0", 97.0),
        ("MOD_317HZ_A", "PRIME_SQ", "317.0", "20.0", 317.0),
        ("MOD_1009HZ_A", "PRIME_SQ", "1009.0", "20.0", 1009.0),
        ("IDLE_2", "IDLE", "20.0", None, 0.0),
        ("IDLE_3", "IDLE", "20.0", None, 0.0),
        ("MOD_1009HZ_B", "PRIME_SQ", "1009.0", "20.0", 1009.0),
        ("MOD_317HZ_B", "PRIME_SQ", "317.0", "20.0", 317.0),
        ("MOD_97HZ_B", "PRIME_SQ", "97.0", "20.0", 97.0),
        ("MOD_23HZ_B", "PRIME_SQ", "23.0", "20.0", 23.0),
        ("IDLE_4", "IDLE", "20.0", None, 0.0),
    ]
    blocks: list[dict[str, Any]] = []
    stim_events: list[dict[str, Any]] = []
    try:
        lock_video0_manual(gain=16, exposure=166)
        subprocess.run(
            ["v4l2-ctl", "-d", "/dev/video2", "--set-fmt-video=width=640,height=360,pixelformat=GREY", "--set-parm=30"],
            check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=5,
        )
        poller.start()
        audio.start()
        rgb.start()
        ir.start()
        time.sleep(1.0)
        for bid, (label, mode, a1, a2, fhz) in enumerate(schedule):
            _check_deadline(25.0)
            t0, t1, edges = run_stimulus(4, mode, a1, a2)
            blocks.append({
                "block_id": bid,
                "label": label,
                "kind": mode.lower(),
                "freq_hz": fhz,
                "t0_mono_s": t0,
                "t1_mono_s": t1,
            })
            for te, st in edges[:64]:
                stim_events.append({"t_mono_s": te, "kind": mode.lower(), "freq_hz": fhz, "state": st, "block_id": bid})
            print(f"  [Phase B] {bid+1:2d}/{len(schedule)} {label:14s} rgb_f={len(rgb.t_mono)} ir_f={len(ir.t_mono)}", flush=True)
            time.sleep(0.2)
        time.sleep(0.5)
    finally:
        rgb.stop()
        ir.stop()
        audio.stop()
        poller.stop()
        restore_video0_defaults()

    tel_path = DATA_DIR / "phase_b_telemetry.npz"
    poller.save_npz(tel_path)

    ir_rm = np.stack(ir.row_means, axis=0) if ir.row_means else np.zeros((0, 360), dtype=np.float32)
    ir_rs = np.stack(ir.row_stds, axis=0) if ir.row_stds else np.zeros((0, 360), dtype=np.float32)
    ir_tm = np.array(ir.t_mono, dtype=np.float64)
    ir_fm = np.array(ir.frame_means, dtype=np.float32)
    ir_unique = np.ones(len(ir_fm), dtype=bool)
    if len(ir_rm) > 1:
        ir_unique[1:] = np.max(np.abs(ir_rm[1:] - ir_rm[:-1]), axis=1) > 1e-4
    ir_led_on = ir_fm > float(np.median(ir_fm)) if len(ir_fm) > 0 else np.zeros(0, dtype=bool)

    rgb_rm = np.stack(rgb.row_means, axis=0) if rgb.row_means else np.zeros((0, 480), dtype=np.float32)
    rgb_rs = np.stack(rgb.row_stds, axis=0) if rgb.row_stds else np.zeros((0, 480), dtype=np.float32)
    rgb_tm = np.array(rgb.t_mono, dtype=np.float64)
    rgb_fm = np.array(rgb.frame_means, dtype=np.float32)

    rows_path = DATA_DIR / "phase_b_rows.npz"
    np.savez_compressed(
        rows_path,
        ir_row_means=ir_rm,
        ir_row_stds=ir_rs,
        ir_t_mono_s=ir_tm,
        ir_frame_means=ir_fm,
        ir_is_unique=ir_unique,
        ir_is_led_on=ir_led_on,
        rgb_row_means=rgb_rm,
        rgb_row_stds=rgb_rs,
        rgb_t_mono_s=rgb_tm,
        rgb_frame_means=rgb_fm,
    )
    manifest = {
        "phase": "B",
        "prereg": "PREREG-S113",
        "audio_raw_path": "local_raw_av/phase_b_dmic.s32le",
        "rgb_raw_path": "local_raw_av/phase_b_rgb.yuyv",
        "ir_raw_path": "local_raw_av/phase_b_ir.grey",
        "rows_npz": "data/phase_b_rows.npz",
        "telemetry_npz": "data/phase_b_telemetry.npz",
        "sample_rate_hz": 48000,
        "channels": 4,
        "dtype": "int32",
        "n_samples": audio.n_samples,
        "audio_start_mono_s": audio.t_start_mono,
        "audio_end_mono_s": audio.t_end_mono,
        "audio_start_utc": audio.t_start_utc,
        "rgb_config": {"w": 640, "h": 480, "fps": 30.0, "gain": 16, "exposure": 166, "power_line_frequency": 0},
        "ir_config": {"w": 640, "h": 360, "fps": 30.0, "unique_frames": int(ir_unique.sum()), "led_on_frames": int((ir_unique & ir_led_on).sum())},
        "rgb_frames": int(len(rgb_tm)),
        "ir_frames": int(len(ir_tm)),
        "rgb_mean_dn": round(float(rgb_fm.mean()), 3) if len(rgb_fm) else 0.0,
        "ir_led_on_mean_dn": round(float(ir_fm[ir_unique & ir_led_on].mean()), 3) if np.any(ir_unique & ir_led_on) else 0.0,
        "ir_led_off_mean_dn": round(float(ir_fm[ir_unique & (~ir_led_on)].mean()), 3) if np.any(ir_unique & (~ir_led_on)) else 0.0,
        "blocks": blocks,
        "stim_events": stim_events,
    }
    (TRACK_DIR / "phase_b_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[PHASE B DONE] rgb_f={len(rgb_tm)} ir_f={len(ir_tm)} (unique={int(ir_unique.sum())}) audio_s={audio.n_samples/48000:.2f}s", flush=True)


def run_phase_c() -> None:
    """Phase C: S113-H2 5 randomized blocks x 6 microarchitectural regimes x 4.0 s + 4ch DMIC + RAPL."""
    _secure_dirs()
    _check_deadline(200.0)
    print("[PHASE C] Starting 5 randomized blocks x 6 CPU microarchitecture regimes...", flush=True)
    regimes = [
        ("IDLE", "IDLE", "4.0", None),
        ("AVX512_FMA", "AVX512_FMA", "4.0", None),
        ("INT_HAMMING_0", "INT_HAMMING_0", "4.0", None),
        ("INT_HAMMING_64", "INT_HAMMING_64", "4.0", None),
        ("DRAM_STREAM", "DRAM_STREAM", "4.0", None),
        ("CSTATE_PULSE_1009HZ", "CSTATE_PULSE", "1009.0", "4.0"),
    ]
    rng = random.Random(20261125)
    audio = DMICRecorder(RAW_DIR / "phase_c_dmic.s32le")
    poller = TelemetryPoller(rate_hz=100.0)
    blocks: list[dict[str, Any]] = []
    try:
        poller.start()
        audio.start()
        time.sleep(0.5)
        for rep_idx in range(5):
            order = list(regimes)
            rng.shuffle(order)
            for reg_name, mode, a1, a2 in order:
                _check_deadline(15.0)
                t0, t1, _ = run_stimulus(4, mode, a1, a2)
                blocks.append({
                    "block_id": rep_idx,
                    "segment_id": len(blocks),
                    "regime": reg_name,
                    "t0_mono_s": t0,
                    "t1_mono_s": t1,
                })
                time.sleep(0.5)  # brief settle gap between regimes
            print(f"  [Phase C] completed randomized block {rep_idx+1}/5", flush=True)
        time.sleep(0.5)
    finally:
        audio.stop()
        poller.stop()

    tel_path = DATA_DIR / "phase_c_telemetry.npz"
    poller.save_npz(tel_path)
    # Annotate each segment with mean telemetry directly in phase_c_manifest.json
    t_arr = np.array([r["t_mono_s"] for r in poller.records], dtype=np.float64)
    for b in blocks:
        m = (t_arr >= b["t0_mono_s"] + 0.15) & (t_arr <= b["t1_mono_s"] - 0.15)
        idxs = np.flatnonzero(m)
        if len(idxs) > 0:
            for k in ("pkg_w", "core_w", "uncore_w", "psys_w", "dark_w", "cpu_fan_rpm", "gpu_fan_rpm", "temp_c"):
                b[k] = round(float(np.mean([poller.records[i][k] for i in idxs])), 3)
        else:
            for k in ("pkg_w", "core_w", "uncore_w", "psys_w", "dark_w", "cpu_fan_rpm", "gpu_fan_rpm", "temp_c"):
                b[k] = 0.0

    manifest = {
        "phase": "C",
        "prereg": "PREREG-S113",
        "audio_raw_path": "local_raw_av/phase_c_dmic.s32le",
        "sample_rate_hz": 48000,
        "channels": 4,
        "dtype": "int32",
        "n_samples": audio.n_samples,
        "audio_duration_s": round(audio.n_samples / 48000.0, 4),
        "audio_rms_per_ch": audio.rms_per_ch,
        "audio_start_mono_s": audio.t_start_mono,
        "audio_end_mono_s": audio.t_end_mono,
        "audio_start_utc": audio.t_start_utc,
        "n_blocks": 5,
        "regimes": [r[0] for r in regimes],
        "blocks": blocks,
        "telemetry_npz": "data/phase_c_telemetry.npz",
    }
    (TRACK_DIR / "phase_c_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[PHASE C DONE] segments={len(blocks)} audio_s={audio.n_samples/48000:.2f}s", flush=True)


def _capture_frames_sync(dev: str, fmt: str, w: int, h: int, bpp: int, n_frames: int, raw_out: Path | None = None) -> np.ndarray:
    _check_deadline(15.0)
    cmd = [
        "ffmpeg", "-loglevel", "error",
        "-f", "v4l2", "-input_format", fmt,
        "-video_size", f"{w}x{h}",
        "-framerate", "30",
        "-i", dev,
        "-frames:v", str(n_frames),
        "-f", "rawvideo", "pipe:1",
    ]
    p = subprocess.run(cmd, capture_output=True, check=True, timeout=20)
    buf = p.stdout
    if raw_out is not None:
        raw_out.write_bytes(buf)
        _chmod_raw(raw_out)
    nf = len(buf) // (w * h * bpp)
    buf = buf[: nf * w * h * bpp]
    if bpp == 2:
        return np.frombuffer(buf, dtype=np.uint8).reshape(nf, h, w, 2)[..., 0].copy()
    return np.frombuffer(buf, dtype=np.uint8).reshape(nf, h, w).copy()


def _frame_stack_stats(stack: np.ndarray, roi_slice: tuple[slice, slice]) -> dict[str, float]:
    f = stack.astype(np.float64)
    mean_img = f.mean(axis=0)
    var_t = f.var(axis=0, ddof=1)
    diff_var = 0.5 * np.diff(f, axis=0).var(axis=0, ddof=1) if len(f) >= 3 else var_t
    r0, r1 = roi_slice
    f_roi = f[:, r0, r1]
    return {
        "n_frames": int(len(f)),
        "mean_dn": round(float(f.mean()), 4),
        "temporal_var_dn2": round(float(var_t.mean()), 5),
        "pairwise_diff_var_dn2": round(float(diff_var.mean()), 5),
        "spatial_fpn_var_dn2": round(float(mean_img.var(ddof=1)), 4),
        "roi_mean_dn": round(float(f_roi.mean()), 4),
        "roi_temporal_var_dn2": round(float(f_roi.var(axis=0, ddof=1).mean()), 5),
        "roi_pairwise_diff_var_dn2": round(float((0.5 * np.diff(f_roi, axis=0).var(axis=0, ddof=1)).mean()), 5),
        "roi_spatial_fpn_var_dn2": round(float(f_roi.mean(axis=0).var(ddof=1)), 4),
        "clipped_high_frac": round(float((stack >= 254).mean()), 6),
        "clipped_low_frac": round(float((stack <= 1).mean()), 6),
    }


def run_phase_d() -> None:
    """Phase D: S113-H4 Manual Exposure PTC sweep + Cool-vs-Warm IR & RGB thermal drift."""
    _secure_dirs()
    _check_deadline(200.0)
    print("[PHASE D] Running /dev/video0 manual PTC sweep + cool-vs-warm IR/RGB snapshots...", flush=True)
    hw = _discover_hwmon()
    exposures = [50, 75, 100, 130, 166, 220, 300, 400, 500, 800, 1200, 1800]
    ptc_steps: list[dict[str, Any]] = []
    thermal_snaps: dict[str, Any] = {}
    rgb_roi = (slice(140, 340), slice(220, 420))
    ir_roi = (slice(80, 280), slice(220, 420))
    try:
        # 1) Manual exposure PTC sweep at fixed gain=0 (broad unsaturated dynamic range)
        lock_video0_manual(gain=0, exposure=50)
        for exp in exposures:
            _check_deadline(20.0)
            subprocess.run(
                ["v4l2-ctl", "-d", "/dev/video0", "-c", f"exposure_time_absolute={exp}"],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=5,
            )
            time.sleep(0.25)
            stack = _capture_frames_sync("/dev/video0", "yuyv422", 640, 480, 2, 66, RAW_DIR / f"phase_d_ptc_exp{exp}.yuyv")
            stack = stack[6:]  # discard first 6 settle frames
            st = _frame_stack_stats(stack, rgb_roi)
            st["exposure"] = exp
            st["gain"] = 0
            st["pkg_temp_c"] = round(_read_int(hw.get("temp_pkg", ""), -1000) / 1000.0, 2)
            st["cpu_fan_rpm"] = _read_int(hw.get("fan_cpu", ""), -1)
            ptc_steps.append(st)
            print(
                f"  [Phase D PTC] exp={exp:4d} mean={st['roi_mean_dn']:6.2f} "
                f"diff_var={st['roi_pairwise_diff_var_dn2']:.4f} clip={st['clipped_high_frac']*100:.2f}%",
                flush=True,
            )

        # 2) Cool baseline snapshot (RGB at gain=16, exp=166 + IR)
        lock_video0_manual(gain=16, exposure=166)
        time.sleep(0.3)
        t_cool = round(_read_int(hw.get("temp_pkg", ""), -1000) / 1000.0, 2)
        fan_cool = _read_int(hw.get("fan_cpu", ""), -1)
        rgb_cool = _capture_frames_sync("/dev/video0", "yuyv422", 640, 480, 2, 66, RAW_DIR / "phase_d_rgb_cool.yuyv")[6:]
        ir_cool = _capture_frames_sync("/dev/video2", "gray", 640, 360, 1, 90, RAW_DIR / "phase_d_ir_cool.grey")
        ir_c_fm = ir_cool.mean(axis=(1, 2))
        ir_c_uniq = np.ones(len(ir_c_fm), dtype=bool)
        ir_c_uniq[1:] = np.abs(np.diff(ir_c_fm)) > 1e-3
        ir_c_on = ir_cool[ir_c_uniq & (ir_c_fm > np.median(ir_c_fm))]
        ir_c_off = ir_cool[ir_c_uniq & (ir_c_fm <= np.median(ir_c_fm))]
        thermal_snaps["cool"] = {
            "pkg_temp_c": t_cool,
            "cpu_fan_rpm": fan_cool,
            "rgb": _frame_stack_stats(rgb_cool, rgb_roi),
            "ir_led_on": _frame_stack_stats(ir_c_on, ir_roi) if len(ir_c_on) >= 4 else {},
            "ir_led_off": _frame_stack_stats(ir_c_off, ir_roi) if len(ir_c_off) >= 4 else {},
        }
        print(f"  [Phase D COOL] T_pkg={t_cool}C rgb_mean={thermal_snaps['cool']['rgb']['roi_mean_dn']}", flush=True)

        # 3) Controlled 30 s 4-thread AVX512 heating burst -> warm snapshot
        _check_deadline(60.0)
        run_stimulus(4, "AVX512_FMA", "30.0", None)
        t_warm = round(_read_int(hw.get("temp_pkg", ""), -1000) / 1000.0, 2)
        fan_warm = _read_int(hw.get("fan_cpu", ""), -1)
        rgb_warm = _capture_frames_sync("/dev/video0", "yuyv422", 640, 480, 2, 66, RAW_DIR / "phase_d_rgb_warm.yuyv")[6:]
        ir_warm = _capture_frames_sync("/dev/video2", "gray", 640, 360, 1, 90, RAW_DIR / "phase_d_ir_warm.grey")
        ir_w_fm = ir_warm.mean(axis=(1, 2))
        ir_w_uniq = np.ones(len(ir_w_fm), dtype=bool)
        ir_w_uniq[1:] = np.abs(np.diff(ir_w_fm)) > 1e-3
        ir_w_on = ir_warm[ir_w_uniq & (ir_w_fm > np.median(ir_w_fm))]
        ir_w_off = ir_warm[ir_w_uniq & (ir_w_fm <= np.median(ir_w_fm))]
        thermal_snaps["warm"] = {
            "pkg_temp_c": t_warm,
            "cpu_fan_rpm": fan_warm,
            "rgb": _frame_stack_stats(rgb_warm, rgb_roi),
            "ir_led_on": _frame_stack_stats(ir_w_on, ir_roi) if len(ir_w_on) >= 4 else {},
            "ir_led_off": _frame_stack_stats(ir_w_off, ir_roi) if len(ir_w_off) >= 4 else {},
        }
        print(f"  [Phase D WARM] T_pkg={t_warm}C (dT={t_warm-t_cool:+.2f}C) rgb_mean={thermal_snaps['warm']['rgb']['roi_mean_dn']}", flush=True)
    finally:
        restore_video0_defaults()

    manifest = {
        "phase": "D",
        "prereg": "PREREG-S113",
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "ptc_steps": ptc_steps,
        "thermal_snapshots": thermal_snaps,
    }
    (TRACK_DIR / "phase_d_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[PHASE D DONE] ptc_steps={len(ptc_steps)}", flush=True)


def run_phase_idle(duration_s: float = 40.0) -> None:
    """Phase IDLE (PREREG-S113-AMENDMENT1): Pure untouched 40s all-sensor baseline (zero synthetic load)."""
    _secure_dirs()
    _check_deadline(duration_s + 25.0)
    print(f"[PHASE IDLE] Pure untouched {duration_s:.0f}s ALL-SENSOR IDLE baseline (4ch DMIC + IR + RGB + 100 Hz RAPL)...", flush=True)
    audio = DMICRecorder(RAW_DIR / "phase_idle_dmic.s32le")
    poller = TelemetryPoller(rate_hz=100.0)
    rgb = PipeVideoCapture("/dev/video0", "yuyv422", 640, 480, 2, RAW_DIR / "phase_idle_rgb.yuyv")
    ir = PipeVideoCapture("/dev/video2", "gray", 640, 360, 1, RAW_DIR / "phase_idle_ir.grey")
    t0 = t1 = 0.0
    try:
        lock_video0_manual(gain=16, exposure=166)
        subprocess.run(
            ["v4l2-ctl", "-d", "/dev/video2", "--set-fmt-video=width=640,height=360,pixelformat=GREY", "--set-parm=30"],
            check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=5,
        )
        poller.start()
        audio.start()
        rgb.start()
        ir.start()
        time.sleep(1.0)
        t0 = time.monotonic()
        end_t = t0 + duration_s
        while time.monotonic() < end_t:
            _check_deadline(15.0)
            time.sleep(min(0.5, max(0.0, end_t - time.monotonic())))
        t1 = time.monotonic()
        time.sleep(0.5)
    finally:
        rgb.stop()
        ir.stop()
        audio.stop()
        poller.stop()
        restore_video0_defaults()

    tel_path = DATA_DIR / "phase_idle_telemetry.npz"
    poller.save_npz(tel_path)
    ir_rm = np.stack(ir.row_means, axis=0) if ir.row_means else np.zeros((0, 360), dtype=np.float32)
    ir_rs = np.stack(ir.row_stds, axis=0) if ir.row_stds else np.zeros((0, 360), dtype=np.float32)
    ir_tm = np.array(ir.t_mono, dtype=np.float64)
    ir_fm = np.array(ir.frame_means, dtype=np.float32)
    ir_unique = np.ones(len(ir_fm), dtype=bool)
    if len(ir_rm) > 1:
        ir_unique[1:] = np.max(np.abs(ir_rm[1:] - ir_rm[:-1]), axis=1) > 1e-4
    ir_led_on = ir_fm > float(np.median(ir_fm)) if len(ir_fm) > 0 else np.zeros(0, dtype=bool)

    rgb_rm = np.stack(rgb.row_means, axis=0) if rgb.row_means else np.zeros((0, 480), dtype=np.float32)
    rgb_rs = np.stack(rgb.row_stds, axis=0) if rgb.row_stds else np.zeros((0, 480), dtype=np.float32)
    rgb_tm = np.array(rgb.t_mono, dtype=np.float64)
    rgb_fm = np.array(rgb.frame_means, dtype=np.float32)

    np.savez_compressed(
        DATA_DIR / "phase_idle_rows.npz",
        ir_row_means=ir_rm,
        ir_row_stds=ir_rs,
        ir_t_mono_s=ir_tm,
        ir_frame_means=ir_fm,
        ir_is_unique=ir_unique,
        ir_is_led_on=ir_led_on,
        rgb_row_means=rgb_rm,
        rgb_row_stds=rgb_rs,
        rgb_t_mono_s=rgb_tm,
        rgb_frame_means=rgb_fm,
    )
    manifest = {
        "phase": "IDLE",
        "prereg": "PREREG-S113-AMENDMENT1",
        "audio_raw_path": "local_raw_av/phase_idle_dmic.s32le",
        "rgb_raw_path": "local_raw_av/phase_idle_rgb.yuyv",
        "ir_raw_path": "local_raw_av/phase_idle_ir.grey",
        "rows_npz": "data/phase_idle_rows.npz",
        "telemetry_npz": "data/phase_idle_telemetry.npz",
        "sample_rate_hz": 48000,
        "channels": 4,
        "dtype": "int32",
        "n_samples": audio.n_samples,
        "audio_rms_per_ch": audio.rms_per_ch,
        "audio_start_mono_s": audio.t_start_mono,
        "audio_end_mono_s": audio.t_end_mono,
        "audio_start_utc": audio.t_start_utc,
        "t0_mono_s": t0,
        "t1_mono_s": t1,
        "rgb_config": {"w": 640, "h": 480, "fps": 30.0, "gain": 16, "exposure": 166, "power_line_frequency": 0},
        "ir_config": {"w": 640, "h": 360, "fps": 30.0, "unique_frames": int(ir_unique.sum()), "led_on_frames": int((ir_unique & ir_led_on).sum())},
        "rgb_frames": int(len(rgb_tm)),
        "ir_frames": int(len(ir_tm)),
        "telemetry_samples": len(poller.records),
    }
    (TRACK_DIR / "phase_idle_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[PHASE IDLE DONE] rgb_f={len(rgb_tm)} ir_f={len(ir_tm)} audio_s={audio.n_samples/48000:.2f}s tel={len(poller.records)}", flush=True)


def run_phase_e1() -> None:
    """Phase E-1 Confirmatory Probe (~5.5 min):
    - E1d-COOL first (while CPU is cool!) -> E1c (linear gamma=100, gain=64 RGB PTC sweep) ->
    - E1b (3x counterbalanced 15s IDLE vs 15s 1009 Hz IR replication) ->
    - E1a (Core 0/4/7 pinned 3001 Hz + 4-thread Lamb dispersion {1009,3001,5003,7919,11003,15013} Hz) ->
    - E1d-WARM (35s steady 4-thread AVX-512 warm-up -> hot IR+RGB snapshot).
    """
    _secure_dirs()
    _check_deadline(400.0)
    hw = _discover_hwmon()
    rgb_roi = (slice(140, 340), slice(220, 420))
    ir_roi = (slice(80, 280), slice(220, 420))
    e1d_snaps: dict[str, Any] = {}
    e1c_steps: list[dict[str, Any]] = []
    e1b_blocks: list[dict[str, Any]] = []
    e1a_blocks: list[dict[str, Any]] = []
    e1a_edges: list[dict[str, Any]] = []

    print("[PHASE E-1] Starting confirmatory capture (E1d-COOL -> E1c -> E1b -> E1a -> E1d-WARM)...", flush=True)
    try:
        # --- 1) E1d-COOL baseline while CPU is cool ---
        lock_video0_manual(gain=64, exposure=100, gamma=100)
        time.sleep(0.25)
        t_cool = round(_read_int(hw.get("temp_pkg", ""), -1000) / 1000.0, 2)
        fan_cool = _read_int(hw.get("fan_cpu", ""), -1)
        rgb_cool = _capture_frames_sync("/dev/video0", "yuyv422", 640, 480, 2, 96, RAW_DIR / "phase_e1d_rgb_cool.yuyv")[6:]
        ir_cool = _capture_frames_sync("/dev/video2", "gray", 640, 360, 1, 90, RAW_DIR / "phase_e1d_ir_cool.grey")
        ic_fm = ir_cool.mean(axis=(1, 2))
        ic_u = np.ones(len(ic_fm), dtype=bool)
        ic_u[1:] = np.abs(np.diff(ic_fm)) > 1e-3
        e1d_snaps["cool"] = {
            "pkg_temp_c": t_cool,
            "cpu_fan_rpm": fan_cool,
            "rgb": _frame_stack_stats(rgb_cool, rgb_roi),
            "ir_led_on": _frame_stack_stats(ir_cool[ic_u & (ic_fm > np.median(ic_fm))], ir_roi),
            "ir_led_off": _frame_stack_stats(ir_cool[ic_u & (ic_fm <= np.median(ic_fm))], ir_roi),
        }
        print(f"  [E1d COOL] T_pkg={t_cool}C rgb_mean={e1d_snaps['cool']['rgb']['roi_mean_dn']}", flush=True)

        # --- 2) E1c: Linear gamma=100, gain=64 RGB PTC sweep ---
        exposures = [50, 75, 100, 140, 200, 280, 400, 560, 800, 1100]
        lock_video0_manual(gain=64, exposure=50, gamma=100)
        for exp in exposures:
            _check_deadline(30.0)
            subprocess.run(
                ["v4l2-ctl", "-d", "/dev/video0", "-c", f"exposure_time_absolute={exp}"],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=5,
            )
            time.sleep(0.22)
            st_arr = _capture_frames_sync("/dev/video0", "yuyv422", 640, 480, 2, 66, RAW_DIR / f"phase_e1c_ptc_exp{exp}.yuyv")[6:]
            st = _frame_stack_stats(st_arr, rgb_roi)
            st["exposure"] = exp
            st["gain"] = 64
            st["gamma"] = 100
            st["pkg_temp_c"] = round(_read_int(hw.get("temp_pkg", ""), -1000) / 1000.0, 2)
            e1c_steps.append(st)
            print(
                f"  [E1c PTC gamma=100 gain=64] exp={exp:4d} mean={st['roi_mean_dn']:6.2f} "
                f"diff_var={st['roi_pairwise_diff_var_dn2']:.4f} clip={st['clipped_high_frac']*100:.2f}%",
                flush=True,
            )
        restore_video0_defaults()

        # --- 3) E1b: Out-of-sample 1009 Hz IR replication (3x counterbalanced 15s IDLE vs 15s 1009 Hz) ---
        print("  [E1b] Starting 3x counterbalanced 15s IDLE vs 15s 1009 Hz IR + 4ch DMIC + RAPL...", flush=True)
        audio_b = DMICRecorder(RAW_DIR / "phase_e1b_dmic.s32le")
        poller_b = TelemetryPoller(rate_hz=100.0)
        ir_b = PipeVideoCapture("/dev/video2", "gray", 640, 360, 1, RAW_DIR / "phase_e1b_ir.grey")
        b_sched = [
            ("IDLE_1", "IDLE", "15.0", None, 0.0),
            ("MOD_1009HZ_1", "PRIME_SQ", "1009.0", "15.0", 1009.0),
            ("MOD_1009HZ_2", "PRIME_SQ", "1009.0", "15.0", 1009.0),
            ("IDLE_2", "IDLE", "15.0", None, 0.0),
            ("IDLE_3", "IDLE", "15.0", None, 0.0),
            ("MOD_1009HZ_3", "PRIME_SQ", "1009.0", "15.0", 1009.0),
        ]
        try:
            subprocess.run(
                ["v4l2-ctl", "-d", "/dev/video2", "--set-fmt-video=width=640,height=360,pixelformat=GREY", "--set-parm=30"],
                check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=5,
            )
            poller_b.start()
            audio_b.start()
            ir_b.start()
            time.sleep(0.8)
            for bid, (lbl, mode, a1, a2, fhz) in enumerate(b_sched):
                _check_deadline(25.0)
                t0, t1, _ = run_stimulus(4, mode, a1, a2)
                e1b_blocks.append({"block_id": bid, "label": lbl, "kind": mode.lower(), "freq_hz": fhz, "t0_mono_s": t0, "t1_mono_s": t1})
                print(f"    [E1b] {bid+1}/6 {lbl:13s} ir_f={len(ir_b.t_mono)}", flush=True)
                time.sleep(0.2)
            time.sleep(0.4)
        finally:
            ir_b.stop()
            audio_b.stop()
            poller_b.stop()

        poller_b.save_npz(DATA_DIR / "phase_e1b_telemetry.npz")
        ir_rm = np.stack(ir_b.row_means, axis=0) if ir_b.row_means else np.zeros((0, 360), dtype=np.float32)
        ir_rs = np.stack(ir_b.row_stds, axis=0) if ir_b.row_stds else np.zeros((0, 360), dtype=np.float32)
        ir_tm = np.array(ir_b.t_mono, dtype=np.float64)
        ir_fm = np.array(ir_b.frame_means, dtype=np.float32)
        ir_u = np.ones(len(ir_fm), dtype=bool)
        if len(ir_rm) > 1:
            ir_u[1:] = np.max(np.abs(ir_rm[1:] - ir_rm[:-1]), axis=1) > 1e-4
        ir_on = ir_fm > float(np.median(ir_fm)) if len(ir_fm) else np.zeros(0, dtype=bool)
        np.savez_compressed(
            DATA_DIR / "phase_e1b_rows.npz",
            ir_row_means=ir_rm, ir_row_stds=ir_rs, ir_t_mono_s=ir_tm,
            ir_frame_means=ir_fm, ir_is_unique=ir_u, ir_is_led_on=ir_on,
        )

        # --- 4) E1a: Core 0/4/7 pinned 3001 Hz + 4-thread Lamb dispersion {1009..15013} Hz ---
        print("  [E1a] Starting Core-0/4/7 pinned 3001 Hz + Lamb dispersion sweep {1009..15013} Hz...", flush=True)
        audio_a = DMICRecorder(RAW_DIR / "phase_e1a_dmic.s32le")
        poller_a = TelemetryPoller(rate_hz=100.0)
        a_sched: list[tuple[str, int, int | None, str, str, str | None, float]] = [
            ("IDLE_START", 1, None, "IDLE", "5.0", None, 0.0),
            ("CORE0_3001HZ", 1, 0, "PRIME_SQ", "3001.0", "10.0", 3001.0),
            ("IDLE_C0", 1, None, "IDLE", "4.0", None, 0.0),
            ("CORE4_3001HZ", 1, 4, "PRIME_SQ", "3001.0", "10.0", 3001.0),
            ("IDLE_C4", 1, None, "IDLE", "4.0", None, 0.0),
            ("CORE7_3001HZ", 1, 7, "PRIME_SQ", "3001.0", "10.0", 3001.0),
            ("IDLE_C7", 1, None, "IDLE", "5.0", None, 0.0),
            ("LAMB_1009HZ", 4, None, "PRIME_SQ", "1009.0", "8.0", 1009.0),
            ("LAMB_3001HZ", 4, None, "PRIME_SQ", "3001.0", "8.0", 3001.0),
            ("LAMB_5003HZ", 4, None, "PRIME_SQ", "5003.0", "8.0", 5003.0),
            ("LAMB_7919HZ", 4, None, "PRIME_SQ", "7919.0", "8.0", 7919.0),
            ("LAMB_11003HZ", 4, None, "PRIME_SQ", "11003.0", "8.0", 11003.0),
            ("LAMB_15013HZ", 4, None, "PRIME_SQ", "15013.0", "8.0", 15013.0),
            ("IDLE_END", 1, None, "IDLE", "5.0", None, 0.0),
        ]
        try:
            poller_a.start()
            audio_a.start()
            time.sleep(0.5)
            for bid, (lbl, nth, cpin, mode, a1, a2, fhz) in enumerate(a_sched):
                _check_deadline(25.0)
                t0, t1, edges = run_stimulus(nth, mode, a1, a2, cpu_pin=cpin)
                e1a_blocks.append({
                    "block_id": bid, "label": lbl, "n_threads": nth, "cpu_pin": cpin,
                    "kind": mode.lower(), "freq_hz": fhz, "t0_mono_s": t0, "t1_mono_s": t1,
                })
                for te, st_v in edges[:64]:
                    e1a_edges.append({"t_mono_s": te, "block_id": bid, "freq_hz": fhz, "state": st_v})
                print(f"    [E1a] {bid+1:2d}/{len(a_sched)} {lbl:13s} dt={t1-t0:.2f}s", flush=True)
                time.sleep(0.15)
            time.sleep(0.4)
        finally:
            audio_a.stop()
            poller_a.stop()
        poller_a.save_npz(DATA_DIR / "phase_e1a_telemetry.npz")

        # --- 5) E1d-WARM: 35 s steady 4-thread AVX512 burn -> hot IR+RGB snapshot ---
        _check_deadline(60.0)
        print("  [E1d WARM] Running 35s steady 4-thread AVX-512 warm-up...", flush=True)
        run_stimulus(4, "AVX512_FMA", "35.0", None)
        lock_video0_manual(gain=64, exposure=100, gamma=100)
        time.sleep(0.25)
        t_warm = round(_read_int(hw.get("temp_pkg", ""), -1000) / 1000.0, 2)
        fan_warm = _read_int(hw.get("fan_cpu", ""), -1)
        rgb_warm = _capture_frames_sync("/dev/video0", "yuyv422", 640, 480, 2, 96, RAW_DIR / "phase_e1d_rgb_warm.yuyv")[6:]
        ir_warm = _capture_frames_sync("/dev/video2", "gray", 640, 360, 1, 90, RAW_DIR / "phase_e1d_ir_warm.grey")
        iw_fm = ir_warm.mean(axis=(1, 2))
        iw_u = np.ones(len(iw_fm), dtype=bool)
        iw_u[1:] = np.abs(np.diff(iw_fm)) > 1e-3
        e1d_snaps["warm"] = {
            "pkg_temp_c": t_warm,
            "cpu_fan_rpm": fan_warm,
            "rgb": _frame_stack_stats(rgb_warm, rgb_roi),
            "ir_led_on": _frame_stack_stats(ir_warm[iw_u & (iw_fm > np.median(iw_fm))], ir_roi),
            "ir_led_off": _frame_stack_stats(ir_warm[iw_u & (iw_fm <= np.median(iw_fm))], ir_roi),
        }
        print(f"  [E1d WARM] T_pkg={t_warm}C (dT={t_warm-t_cool:+.2f}C) rgb_mean={e1d_snaps['warm']['rgb']['roi_mean_dn']}", flush=True)
    finally:
        restore_video0_defaults()

    manifest = {
        "phase": "E1",
        "prereg": "PREREG-S113",
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "e1a": {
            "audio_raw_path": "local_raw_av/phase_e1a_dmic.s32le",
            "sample_rate_hz": 48000, "channels": 4, "dtype": "int32",
            "n_samples": audio_a.n_samples,
            "audio_rms_per_ch": audio_a.rms_per_ch,
            "audio_start_mono_s": audio_a.t_start_mono,
            "audio_end_mono_s": audio_a.t_end_mono,
            "telemetry_npz": "data/phase_e1a_telemetry.npz",
            "blocks": e1a_blocks,
            "stim_events": e1a_edges,
        },
        "e1b": {
            "audio_raw_path": "local_raw_av/phase_e1b_dmic.s32le",
            "ir_raw_path": "local_raw_av/phase_e1b_ir.grey",
            "rows_npz": "data/phase_e1b_rows.npz",
            "telemetry_npz": "data/phase_e1b_telemetry.npz",
            "sample_rate_hz": 48000, "channels": 4, "dtype": "int32",
            "n_samples": audio_b.n_samples,
            "audio_start_mono_s": audio_b.t_start_mono,
            "audio_end_mono_s": audio_b.t_end_mono,
            "ir_frames": int(len(ir_tm)),
            "ir_unique_frames": int(ir_u.sum()),
            "blocks": e1b_blocks,
        },
        "e1c_ptc_linear": e1c_steps,
        "e1d_thermal_ramp": e1d_snaps,
    }
    (TRACK_DIR / "phase_e1_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[PHASE E-1 DONE] e1a_s={audio_a.n_samples/48000:.2f}s e1b_ir={len(ir_tm)} e1c_steps={len(e1c_steps)} dT={e1d_snaps['warm']['pkg_temp_c']-e1d_snaps['cool']['pkg_temp_c']:+.2f}C", flush=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", choices=["A", "IDLE", "B", "C", "D", "E1"], required=True)
    args = ap.parse_args()
    _require(STIM_BIN.exists(), f"missing compiled stimulus binary: {STIM_BIN}")
    if args.phase == "A":
        run_phase_a()
    elif args.phase == "IDLE":
        run_phase_idle(40.0)
    elif args.phase == "B":
        run_phase_b()
    elif args.phase == "C":
        run_phase_c()
    elif args.phase == "D":
        run_phase_d()
    elif args.phase == "E1":
        run_phase_e1()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
