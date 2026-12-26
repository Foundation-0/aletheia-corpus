#!/usr/bin/env python3
"""Reusable out-of-band physical VRAM monitor & hard cap enforcement (R2-10).

Extracted from Stage-2 post-R6 battle-tested harness for Stage-3+ reuse:
  - Separate PyTorch allocator ceiling (<=5632 MiB) & physical GPU cap (<=6144 MiB)
    with explicit headroom (512 MiB) for CUDA context/cuBLAS/cuDNN workspaces.
  - Continuous 50 Hz NVML / cuda.mem_get_info physical VRAM monitor.
  - Preserves initial NVML probe reading and final boundary sample.
  - Idempotent stop() with bounded join: if worker outlives stop_timeout_s,
    sets shutdown_timed_out=True and permanently poisons peak to NaN.
  - Zero bare asserts (R4-safe under python -O).
"""

from __future__ import annotations

import ctypes
import ctypes.util
import math
import os
import threading
from typing import Any, Callable

VRAM_CAP_MIB = 6144.0
VRAM_ALLOC_HEADROOM_MIB = 512.0
VRAM_ALLOC_CEILING_MIB = VRAM_CAP_MIB - VRAM_ALLOC_HEADROOM_MIB
POST_EXIT_VRAM_CAP_MIB = 50.0


def require(cond: bool, msg: str) -> None:
    """R4-safe invariant check active even under python -O."""
    if not cond:
        raise RuntimeError(msg)


def finite_in_range(v: Any, lo: float, hi: float) -> bool:
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return False
    fv = float(v)
    return math.isfinite(fv) and (lo <= fv <= hi)


def safe_max_finite(a: float, b: float) -> float:
    """NaN/Inf-poisoning max: any non-finite input propagates NaN permanently."""
    if not (math.isfinite(a) and math.isfinite(b)):
        return float("nan")
    return a if a >= b else b


def safe_vram_max(*vals: float) -> float:
    """NaN-poisoning max over VRAM readings (rejects negative/non-finite readings)."""
    out = 0.0
    for v in vals:
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            return float("nan")
        fv = float(v)
        if not math.isfinite(fv) or fv < 0.0:
            return float("nan")
        if fv > out:
            out = fv
    return out


def measure_device_vram_mib(device: Any) -> tuple[float, float, float]:
    """Return (max_allocated_mib, max_reserved_mib, physical_device_used_mib)."""
    if getattr(device, "type", "cpu") != "cuda":
        return 0.0, 0.0, 0.0
    import torch

    torch.cuda.synchronize()
    alloc = torch.cuda.max_memory_allocated(device) / (1024 ** 2)
    res = torch.cuda.max_memory_reserved(device) / (1024 ** 2)
    free_b, total_b = torch.cuda.mem_get_info(device)
    used = (total_b - free_b) / (1024 ** 2)
    return float(alloc), float(res), float(used)


def enforce_phase_vram(
    phase: str,
    arm: str,
    alloc_mib: float,
    res_mib: float,
    dev_used_mib: float,
    alloc_ceiling_mib: float = VRAM_ALLOC_CEILING_MIB,
    phys_cap_mib: float = VRAM_CAP_MIB,
) -> None:
    """Enforce separate allocator & physical caps + cross-phase monotonicity."""
    require(
        finite_in_range(alloc_mib, 0.0, alloc_ceiling_mib),
        f"R2-10 allocator cap exceeded ({phase} {arm}): {alloc_mib:.1f} > {alloc_ceiling_mib:.1f} MiB",
    )
    require(
        finite_in_range(res_mib, 0.0, alloc_ceiling_mib),
        f"R2-10 reserved cap exceeded ({phase} {arm}): {res_mib:.1f} > {alloc_ceiling_mib:.1f} MiB",
    )
    require(
        finite_in_range(dev_used_mib, 0.0, phys_cap_mib),
        f"R2-10 physical GPU VRAM cap exceeded ({phase} {arm}): {dev_used_mib:.1f} > {phys_cap_mib:.1f} MiB",
    )
    require(
        float(alloc_mib) <= float(res_mib) + 1e-6 and float(res_mib) <= float(dev_used_mib) + 1e-6,
        f"R2-10 VRAM hierarchy violated ({phase} {arm}): alloc={alloc_mib:.1f}, res={res_mib:.1f}, dev={dev_used_mib:.1f}",
    )


class _NvmlMemoryStruct(ctypes.Structure):
    _fields_ = [("total", ctypes.c_ulonglong), ("free", ctypes.c_ulonglong), ("used", ctypes.c_ulonglong)]


class _NvmlMemoryV2Struct(ctypes.Structure):
    _fields_ = [
        ("version", ctypes.c_uint),
        ("total", ctypes.c_ulonglong),
        ("reserved", ctypes.c_ulonglong),
        ("free", ctypes.c_ulonglong),
        ("used", ctypes.c_ulonglong),
    ]


def make_nvml_sampler(device: Any) -> tuple[Callable[[], float], float] | None:
    """Out-of-band NVML v2 physical VRAM sampler (excludes ~297 MiB driver-reserved memory)."""
    if getattr(device, "type", "cpu") != "cuda":
        return None
    lib_name = ctypes.util.find_library("nvidia-ml")
    if not lib_name:
        return None
    try:
        lib = ctypes.CDLL(lib_name)
        if lib.nvmlInit_v2() != 0:
            return None
        vis = os.environ.get("CUDA_VISIBLE_DEVICES", "0").split(",")
        dev_idx = getattr(device, "index", None)
        local_idx = 0 if dev_idx is None else int(dev_idx)
        tok = vis[local_idx].strip() if local_idx < len(vis) else str(local_idx)
        handle = ctypes.c_void_p()
        if tok.isdigit():
            rc = lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(int(tok)), ctypes.byref(handle))
        else:
            rc = lib.nvmlDeviceGetHandleByUUID(tok.encode("utf-8"), ctypes.byref(handle))
        if rc != 0:
            return None

        has_v2 = hasattr(lib, "nvmlDeviceGetMemoryInfo_v2")
        if not has_v2:
            return None
        v2_ver = ctypes.sizeof(_NvmlMemoryV2Struct) | (2 << 24)

        def _sample() -> float:
            mem2 = _NvmlMemoryV2Struct()
            mem2.version = v2_ver
            if lib.nvmlDeviceGetMemoryInfo_v2(handle, ctypes.byref(mem2)) != 0:
                return float("nan")
            return float(mem2.used) / float(1024 ** 2)

        initial_val = _sample()
        if not math.isfinite(initial_val):
            return None
        return _sample, initial_val
    except Exception:
        return None


class PhysicalVRAMMonitor:
    """Continuous 50 Hz physical VRAM monitor with fail-closed shutdown poisoning (R2-10)."""

    def __init__(
        self,
        device: Any,
        interval_s: float = 0.02,
        sample_fn: Callable[[], float] | None = None,
        stop_timeout_s: float = 2.0,
    ) -> None:
        self.device = device
        self.interval_s = float(interval_s)
        self.stop_timeout_s = float(stop_timeout_s)
        self._lock = threading.Lock()
        self._stop_ev = threading.Event()
        self._paused = threading.Event()
        self._thread: threading.Thread | None = None
        self._stopped: bool = False
        self.shutdown_timed_out: bool = False
        self._peak_mib: float = 0.0
        self.sample_count: int = 0
        if sample_fn is not None:
            self._sample_fn = sample_fn
            self.backend = "injected"
        elif getattr(device, "type", "cpu") == "cuda":
            nvml_pair = make_nvml_sampler(device)
            if nvml_pair is not None:
                self._sample_fn, init_val = nvml_pair
                self.backend = "nvml_v2"
                self._record_value(init_val)
            else:
                import torch

                def _cuda_mem_info() -> float:
                    free_b, total_b = torch.cuda.mem_get_info(device)
                    return float(total_b - free_b) / float(1024 ** 2)

                self._sample_fn = _cuda_mem_info
                self.backend = "cuda_mem_get_info"
        else:
            self._sample_fn = lambda: 0.0
            self.backend = "cpu_noop"

    def _record_value(self, val: Any) -> float:
        if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)) or float(val) < 0.0:
            fv = float("nan")
        else:
            fv = float(val)
        with self._lock:
            self.sample_count += 1
            self._peak_mib = safe_max_finite(self._peak_mib, fv)
            return self._peak_mib

    def sample_now(self) -> float:
        try:
            v = self._sample_fn()
        except Exception:
            v = float("nan")
        return self._record_value(v)

    def _loop(self) -> None:
        while not self._stop_ev.is_set():
            if not self._paused.is_set():
                self.sample_now()
            self._stop_ev.wait(self.interval_s)

    def start(self) -> "PhysicalVRAMMonitor":
        with self._lock:
            self._stopped = False
        self.sample_now()
        self._stop_ev.clear()
        self._thread = threading.Thread(target=self._loop, name="phys-vram-mon", daemon=True)
        self._thread.start()
        return self

    def pause(self) -> None:
        self._paused.set()

    def resume(self) -> None:
        self._paused.clear()
        self.sample_now()

    def stop(self) -> float:
        """Idempotent fail-closed shutdown: poisons peak to NaN if worker outlives join."""
        with self._lock:
            if self._stopped:
                return self._peak_mib
            self._stopped = True
            thr = self._thread
            self._thread = None
        self._stop_ev.set()
        if thr is not None:
            thr.join(timeout=self.stop_timeout_s)
            if thr.is_alive():
                with self._lock:
                    self.shutdown_timed_out = True
                    self._peak_mib = float("nan")
                return float("nan")
        return self.sample_now()

    def peak_mib(self) -> float:
        with self._lock:
            return self._peak_mib
