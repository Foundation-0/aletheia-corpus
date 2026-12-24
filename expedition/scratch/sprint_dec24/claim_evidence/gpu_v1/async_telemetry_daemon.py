"""Single CPython writer. Only the guarded benchmark starts hardware polling."""
import ctypes as ct
import threading
from collections import deque
from pathlib import Path
from time import perf_counter_ns as now
from typing import NamedTuple

PERIOD = 50_000_000
STALE = 150_000_000
RAPL = Path("/sys/class/powercap/intel-rapl-mmio:0")
HW_FAULT = 0x08 | 0x40 | 0x80  # HW slowdown, thermal slowdown or power brake
NOISE = (.0004, .0009, .0064, .0025, .01)
DRIFT = (.0001, .0003, .0016, .0007, .002)


class Decision(NamedTuple):
    tile_budget: int
    active_rank: int
    precision_mode: str


class Snapshot(NamedTuple):
    seq: int
    sampled: int
    action: Decision
    shuffled_seq: int
    shuffled_key: int


def interlock(s):
    if s["gpu_c"] >= 82 or s["throttle"] & HW_FAULT or s["vram_mib"] >= 3900:
        raise RuntimeError(f"GPU interlock {s}")


def spectral(diag, noise, candidates):
    """SEIG-5 for direct sensors. Diagonal eigenvalues are exact."""
    def score(i):
        post = diag.copy()
        post[i] *= noise[i] / (diag[i] + noise[i])
        return max(post), sum(post), i
    return min(candidates, key=score)


class Controller:
    def __init__(self):
        self.mean = [0.] * 5
        self.diag = [.04] * 5

    def update(self, s):
        interlock(s)
        z = [s["gpu_c"]/82, s["vram_mib"]/4096, s["power_w"]/180,
             s["cpu_c"]/110, s["pkg_w"]/140]
        if not any(self.mean):
            self.mean = z.copy()
        d = [v + q for v, q in zip(self.diag, DRIFT)]
        # Three direct observations per tick in the filter. All raw channels
        # remain available to the interlocks even if the posterior lags.
        order = []
        for _ in range(3):
            i = spectral(d, NOISE, set(range(5)).difference(order))
            order.append(i)
            gain = d[i] / (d[i] + NOISE[i])
            self.mean[i] += gain * (z[i] - self.mean[i])
            d[i] -= gain * d[i]  # scalar Woodbury-Schur downdate
        self.diag = d
        upper = max(m + v**.5 for m, v in zip(self.mean, d))
        limited = upper >= .98 or s["gpu_c"] >= 79 or s["vram_mib"] >= 3600
        action = Decision(8, 4, "fp16") if limited else Decision(14, 8, "fp32")
        return action, dict(order=order, mean=self.mean.copy(), diag=d, upper=upper)


class Memory(ct.Structure):
    _fields_ = [("version", ct.c_uint)] + [
        (name, ct.c_ulonglong) for name in ("total", "reserved", "free", "used")]


class Sensors:
    def __init__(self):
        self.cpu = next(p.with_name("temp1_input")
                        for p in Path("/sys/class/hwmon").glob("hwmon*/temp1_label")
                        if p.read_text().strip() == "Package id 0")
        self.wrap = int((RAPL / "max_energy_range_uj").read_text())
        self.previous = None
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.dev = ct.c_void_p()
        self.check(self.lib.nvmlInit_v2())
        self.check(self.lib.nvmlDeviceGetHandleByIndex_v2(0, ct.byref(self.dev)))

    @staticmethod
    def check(rc):
        if rc:
            raise OSError(f"NVML error {rc}")

    def get(self, field, *args, dtype=ct.c_uint):
        val = dtype()
        if dtype is Memory:
            val.version = ct.sizeof(Memory) | (2 << 24)
        self.check(getattr(self.lib, "nvmlDeviceGet" + field)(self.dev, *args, ct.byref(val)))
        return val.used if dtype is Memory else val.value

    def sample(self):
        s = dict(ns=now(), gpu_c=self.get("Temperature", 0),
                 throttle=self.get("CurrentClocksThrottleReasons", dtype=ct.c_ulonglong),
                 vram_mib=self.get("MemoryInfo_v2", dtype=Memory) / 2**20)
        interlock(s)
        s.update(power_ns=now(), power_w=self.get("PowerUsage") / 1000,
                 sm_mhz=self.get("ClockInfo", 1), mem_mhz=self.get("ClockInfo", 2))
        uj = int((RAPL / "energy_uj").read_text())
        t = now()
        watts = 0.
        if self.previous:
            prev, start = self.previous
            watts = ((uj - prev) % self.wrap) * 1000 / (t - start)
        self.previous = uj, t
        s.update(rapl_uj=uj, rapl_ns=t, pkg_w=watts, cpu_c=int(self.cpu.read_text()) / 1000)
        return s


def shuffle_key(s):
    return (round(s["power_w"] * 1000) + s["sm_mhz"] + s["gpu_c"]) % 64


class Telemetry:
    def __init__(self):
        self.ring = deque(maxlen=2048)
        self.latest = self.error = None
        self.ready = threading.Event()
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.run, daemon=True, name="nvml-20Hz")

    def run(self):
        try:
            src, ctrl = Sensors(), Controller()
            self.meta = dict(cpu=str(src.cpu), rapl=str(RAPL), wrap_uj=src.wrap)
            tick = now()
            while not self.stop.is_set():
                row = src.sample()
                action, state = ctrl.update(row)
                seq = len(self.ring)
                if seq == self.ring.maxlen:
                    raise RuntimeError("trace capacity exceeded")
                # Derange the preceding block of four published observations.
                j = (seq // 4 - 1) * 4 + (seq + 1) % 4 if seq >= 4 else 0
                key = shuffle_key(self.ring[j] if seq else row)
                row.update(seq=seq, state=state, action=action, shuffled_seq=j,
                           shuffled_key=key, published=now())
                self.ring.append(row)
                self.latest = Snapshot(seq, row["ns"], action, j, key)
                self.ready.set()
                tick += PERIOD
                if tick < now():
                    tick = now() + PERIOD
                self.stop.wait(max(0, tick - now()) / 1e9)
        except BaseException as exc:
            self.error = exc
            self.ready.set()

    def read(self):
        # CPython publishes a single immutable reference under the GIL.
        snap = self.latest
        if self.error is not None:
            raise RuntimeError("sensor shutdown") from self.error
        if snap is None or now() - snap.sampled > STALE:
            raise RuntimeError("stale telemetry")
        return snap

    def __enter__(self):
        self.thread.start()
        self.ready.wait(3)
        self.read()
        return self

    def __exit__(self, *exc):
        self.stop.set()
        self.thread.join(2)
        if self.thread.is_alive() or self.error:
            raise RuntimeError("telemetry failed") from self.error
        ct.CDLL("libnvidia-ml.so.1").nvmlShutdown()
