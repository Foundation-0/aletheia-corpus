"""Fail-closed NVML v2 sampler. There is no estimated-power fallback."""

import ctypes as ct
import itertools
import math
import threading
import time

from cdqi_1m_protocol import require


class Memory(ct.Structure):
    _fields_ = [("version", ct.c_uint)] + [(n, ct.c_ulonglong) for n in ("total", "reserved", "free", "used")]


class NVML:
    def __init__(self):
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.call("nvmlInit_v2")
        self.device = ct.c_void_p()
        self.call("nvmlDeviceGetHandleByIndex_v2", 0, ct.byref(self.device))
        buf = ct.create_string_buffer(96)
        self.call("nvmlDeviceGetUUID", self.device, buf, len(buf))
        self.uuid = buf.value.decode()

    def call(self, name, *args):
        require(getattr(self.lib, name)(*args) == 0, f"NVML {name}")

    def __call__(self):
        power = ct.c_uint()
        mem = Memory(version=ct.sizeof(Memory) | (2 << 24))
        self.call("nvmlDeviceGetPowerUsage", self.device, ct.byref(power))
        self.call("nvmlDeviceGetMemoryInfo_v2", self.device, ct.byref(mem))
        return time.monotonic(), power.value / 1000, mem.used / 2**20


def integrate(points, tokens):
    require(type(tokens) is int and tokens > 0 and len(points) >= 2, "telemetry coverage")
    for t, w, m in points:
        require(
            all(type(z) in (int, float) and math.isfinite(z) for z in (t, w, m))
            and 0 < w <= 1000
            and 0 <= m < 5632,
            "telemetry sample",
        )
    dt = points[-1][0] - points[0][0]
    gaps = [b[0] - a[0] for a, b in itertools.pairwise(points)]
    require(min(gaps) > 0 and max(gaps) < 1, "telemetry gap")
    joules = math.fsum(gap * (a[1] + b[1]) / 2 for gap, a, b in zip(gaps, points, points[1:]))
    return {
        "nvml_avg_power_w": joules / dt,
        "energy_j_per_tok": joules / tokens,
        "energy_tok_per_j": tokens / joules,
        "energy_wh_run": joules / 3600,
        "seconds": dt,
        "tokens": tokens,
        "samples": len(points),
        "max_gap_s": max(gaps),
        "peak_mib": max(p[2] for p in points),
    }


class Monitor:
    def __init__(self, sampler):
        self.sample = sampler
        self.stop_event = threading.Event()
        self.points = []
        self.lock = threading.Lock()
        self.error = None
        self.thread = threading.Thread(target=self.loop, daemon=True)

    def check(self):
        if self.error is not None:
            raise RuntimeError("NVML monitor failed") from self.error

    def mark(self):
        self.check()
        with self.lock:
            p = self.sample()
            require(0 < p[1] <= 1000 and 0 <= p[2] < 5632, "telemetry sample")
            self.points.append(p)
            return len(self.points) - 1

    def loop(self):
        try:
            while not self.stop_event.wait(0.02):
                self.mark()
        except Exception as exc:  # noqa: BLE001 - transfer every sampler failure to the main thread
            self.error = exc

    def __enter__(self):
        self.mark()
        self.thread.start()
        return self

    def __exit__(self, *args):
        self.stop_event.set()
        self.thread.join(2)
        require(not self.thread.is_alive(), "NVML shutdown")
        self.mark()
