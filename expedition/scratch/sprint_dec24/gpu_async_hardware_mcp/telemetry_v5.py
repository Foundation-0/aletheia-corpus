"""20 Hz CPython single-writer telemetry and laptop SEIG-5 controller."""
import ctypes as ct
import os
import threading
import time
from pathlib import Path
from time import perf_counter_ns as now
PERIOD = 50_000_000
STALE = 150_000_000
RAPL = Path("/sys/class/powercap/intel-rapl-mmio:0")
HW_FAULT = 0x08 | 0x40 | 0x80  # HW slowdown, thermal slowdown or power brake
NOISE = (.004, .0009, .0064, .0025, .01)
DRIFT = (.018, .0003, .0016, .0007, .002)
SOFT, HARD, RESUME = 72, 78, 75
REGIMES = (35,25)


def interlock(s):
    if not 0 < s["gpu_c"] or s["throttle"] & HW_FAULT or not 0 <= s["vram_mib"] < 4096:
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
        self.cool = False

    def update(self, s):
        interlock(s)
        z = [s["gpu_c"]/75., s["vram_mib"]/8192., s["power_w"]/80,
             s["sm_mhz"]/2100., s["util"]/125.]
        if not any(self.mean):
            self.mean = z.copy()
        d = [v + q for v, q in zip(self.diag, DRIFT)]
        # Three direct observations per tick in the filter. All raw channels
        # remain available to the interlocks even if the posterior lags.
        order = []
        for _ in range(3):
            i = 0 if not order else spectral(d, NOISE, set(range(5)).difference(order))
            order.append(i)
            gain = d[i] / (d[i] + NOISE[i])
            self.mean[i] += gain * (z[i] - self.mean[i])
            d[i] -= gain * d[i]  # scalar Woodbury-Schur downdate
        self.diag = d
        upper = max(m + v**.5 for m, v in zip(self.mean, d))
        self.cool = (upper >= .98 or (self.cool and upper > .92)
                     or s["gpu_c"] >= SOFT or s["vram_mib"] >= 3600)
        action = REGIMES[int(self.cool)]
        return action, dict(order=order, mean=self.mean.copy(), diag=d, upper=upper)


class Memory(ct.Structure):
    _fields_ = [("version", ct.c_uint)] + [
        (name, ct.c_ulonglong) for name in ("total", "reserved", "free", "used")]


class Util(ct.Structure):
    _fields_ = [("gpu",ct.c_uint),("memory",ct.c_uint)]


class Sensors:
    def __init__(self):
        if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
            raise RuntimeError("guard required")
        self.cpu = next(p.with_name("temp1_input")
                        for p in Path("/sys/class/hwmon").glob("hwmon*/temp1_label")
                        if p.read_text().strip() == "Package id 0")
        self.wrap = int((RAPL / "max_energy_range_uj").read_text())
        self.previous = None
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.dev = ct.c_void_p()
        self.check(self.lib.nvmlInit_v2())
        self.check(self.lib.nvmlDeviceGetHandleByIndex_v2(0, ct.byref(self.dev)))

        self.events = ct.c_void_p()
        self.supported = self.get("SupportedEventTypes",dtype=ct.c_ulonglong)
        self.watch = self.supported & 0xb  # single, double bit ECC and Xid
        if self.watch:
            self.check(self.lib.nvmlEventSetCreate(ct.byref(self.events)))
            self.check(self.lib.nvmlDeviceRegisterEvents(self.dev,ct.c_ulonglong(self.watch),self.events))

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
        util = Util()
        self.check(self.lib.nvmlDeviceGetUtilizationRates(self.dev,ct.byref(util)))
        s.update(util=util.gpu,events=0)
        if self.watch:
            data = (ct.c_ulonglong*16)()
            rc = self.lib.nvmlEventSetWait_v2(self.events,ct.byref(data),0)
            if rc!=10:  # timeout means empty queue
                self.check(rc)
                raise RuntimeError(f"NVML fault event {list(data)[:3]}")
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
        self.ring = []
        self.live = True
        self.latest = self.error = None
        self.ready = threading.Event()
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.run, daemon=True, name="nvml-20Hz")

    def run(self):
        try:
            src, ctrl = Sensors(), Controller()
            self.meta = dict(supported=src.supported,watch=src.watch,cpu=str(src.cpu), rapl=str(RAPL), wrap_uj=src.wrap)
            tick = now()
            paused = False
            while not self.stop.is_set():
                row = src.sample()
                action, state = ctrl.update(row)
                seq = len(self.ring)
                j = (seq // 4 - 1) * 4 + (seq + 1) % 4 if seq >= 4 else 0
                key = shuffle_key(self.ring[j] if seq else row)
                paused = row["gpu_c"] >= HARD or (paused and row["gpu_c"] > RESUME)
                # Low byte = shuffled table and graph index. Sequence also
                # indexes the common safety check, shared by every arm.
                word = (seq << 8) | ((key + 1) << 1) | REGIMES.index(action)
                row.update(seq=seq, state=state, action=action, shuffled_seq=j,
                           shuffled_key=key, paused=paused, word=word, published=now())
                self.ring.append(row)
                self.latest = word
                self.ready.set()
                tick += PERIOD
                if tick < now():
                    tick = now() + PERIOD
                self.stop.wait(max(0, tick - now()) / 1e9)
            if src.watch:
                src.check(src.lib.nvmlEventSetFree(src.events))
        except BaseException as exc:
            self.error = exc
            if getattr(self, "live", False):
                import sys
                print("FATAL GPU SENSOR INTERLOCK", repr(exc), file=sys.stderr, flush=True)
                os._exit(85)
            self.ready.set()

    def wait_safe(self):
        # Only call outside timed blocks. Setup/JIT may temporarily hold the GIL.
        while True:
            if self.error:
                raise RuntimeError("sensor failed") from self.error
            if self.latest is not None:
                s = self.ring[self.latest >> 8]
                if not s["paused"] and now() - s["ns"] < 90_000_000:
                    return
            time.sleep(.005)

    def __enter__(self):
        self.thread.start()
        self.ready.wait(3)
        self.wait_safe()
        return self

    def __exit__(self, *exc):
        self.stop.set()
        self.thread.join(2)
        if self.thread.is_alive() or self.error:
            raise RuntimeError("telemetry failed") from self.error
        ct.CDLL("libnvidia-ml.so.1").nvmlShutdown()
