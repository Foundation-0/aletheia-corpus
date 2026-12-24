import os, time, json, threading, ctypes as c
from pathlib import Path

if os.getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1" or os.getenv("WEIGHTS") != "0":
    raise RuntimeError("use run.sh")
start = time.monotonic_ns()
lib = c.CDLL("libnvidia-ml.so.1")
h = c.c_void_p()


def check(code):
    if code:
        raise RuntimeError("NVML", code)


check(lib.nvmlInit_v2())
check(lib.nvmlDeviceGetHandleByIndex_v2(0, c.byref(h)))


def energy():
    value = c.c_ulonglong()
    if not lib.nvmlDeviceGetTotalEnergyConsumption(h, c.byref(value)):
        return value.value


def sample():
    power = c.c_uint()
    memory = (c.c_ulonglong * 3)()
    check(lib.nvmlDeviceGetPowerUsage(h, c.byref(power)))
    check(lib.nvmlDeviceGetMemoryInfo(h, c.byref(memory)))
    return [time.monotonic_ns() - start, power.value, memory[2]]


e0 = energy()
samples = [sample()]
stop = threading.Event()


def poll():
    while not stop.wait(0.1):
        samples.append(sample())


thread = threading.Thread(target=poll, daemon=True)
thread.start()
import torch as t

t.set_num_threads(2)
t.backends.cuda.matmul.allow_tf32 = False


def finish(name, rows):
    t.cuda.synchronize()
    stop.set()
    thread.join()
    samples.append(sample())
    e1 = energy()
    integ = sum((b[0] - a[0]) * (a[1] + b[1]) for a, b in zip(samples, samples[1:])) / 2e12
    duration = samples[-1][0]
    out = dict(
        device=t.cuda.get_device_name(),
        torch=t.__version__,
        weights=0,
        wall_ns=duration,
        nvml_counter_J=None if e0 is None or e1 is None else (e1 - e0) / 1000,
        nvml_integral_J=integ,
        mean_W=integ * 1e9 / duration,
        peak_W=max(s[1] for s in samples) / 1000,
        peak_used_bytes=max(s[2] for s in samples),
        peak_alloc_bytes=t.cuda.max_memory_allocated(),
        samples_ns_mW_bytes=samples,
        results=rows,
    )
    Path(name + ".json").write_text(json.dumps(out, allow_nan=False, indent=1) + "\n")
    check(lib.nvmlShutdown())
