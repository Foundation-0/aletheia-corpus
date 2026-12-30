"""The only CUDA entry point. Keep the study frame out of teardown."""

import ctypes as ct
import gc
import os
import signal
import subprocess
import sys
import threading
import time
import traceback

import torch

from common import LIMIT, ROOT, filehash, integrate, need, read, sealed, write


class Memory(ct.Structure):
    _fields_ = [(name, ct.c_ulonglong) for name in ("total", "free", "used")]


class Board:
    def __init__(self):
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.handle = ct.c_void_p()
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.track, daemon=True)
        self.meters = {}
        self.trace = []
        self.errors = []
        self.active = False

    def start(self):
        self.call("nvmlInit_v2")
        self.active = True
        self.call("nvmlDeviceGetHandleByIndex_v2", 0, ct.byref(self.handle))
        self.trace.append(self.sample())
        self.thread.start()

    def call(self, name, *args):
        need(getattr(self.lib, name)(*args) == 0, name)

    def sample(self):
        p = ct.c_uint()
        mem = Memory()
        self.call("nvmlDeviceGetPowerUsage", self.handle, ct.byref(p))
        self.call("nvmlDeviceGetMemoryInfo", self.handle, ct.byref(mem))
        need(p.value > 0 and 0 < mem.used < LIMIT, "NVML bounds")
        return [time.monotonic_ns(), p.value, mem.used]

    def track(self):
        try:
            due = time.monotonic()
            while not self.stop.is_set():
                self.trace.append(self.sample())
                due += 0.01
                now = time.monotonic()
                if due < now:
                    due = now + 0.01
                self.stop.wait(due - now)
        except BaseException as e:
            self.errors.append(str(e))

    def measure(self, key, tokens, fn):
        need(key not in self.meters and not self.errors, key)
        torch.cuda.synchronize()
        start = self.sample()
        result = fn()
        torch.cuda.synchronize()
        end = self.sample()
        trace = [start] + [v for v in self.trace if start[0] < v[0] < end[0]] + [end]
        m = integrate(trace, tokens)
        need(not self.errors, "NVML thread")
        self.meters[key] = dict(**m, trace_ns_mW_bytes=trace)
        return result, m

    def close(self):
        self.stop.set()
        if self.thread.ident is not None:
            self.thread.join()
        if self.active:
            self.call("nvmlShutdown")
        need(not self.errors and self.trace, "NVML failed")


def cleanup():
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()


def release_exception(e):
    visited = set()
    while e is not None and id(e) not in visited:
        visited.add(id(e))
        traceback.clear_frames(e.__traceback__)
        e.__traceback__ = None
        e = e.__context__ or e.__cause__


class InjectedFault(Exception):
    pass


def handle_term(*_):
    raise InterruptedError("guard termination")


def run(name, fn):
    os.chdir(ROOT)
    pre, seal = sealed()
    need(
        os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
        and os.environ.get("ALETHEIA_RESOURCE_GUARD_LOCK"),
        "K06",
    )
    env = {k: os.environ.get(k) for k in pre["env"]}
    need(
        env == pre["env"] and sys.flags.isolated and sys.dont_write_bytecode,
        "environment",
    )
    need(
        subprocess.run(["pgrep", "-x", "lake|lean|leanchecker"]).returncode == 1, "Lean"
    )
    path = ROOT / "STAGE1_VERDICT.json"
    stage = read(path) if path.exists() else dict(prereg=seal, runs={})
    need(
        stage["prereg"] == seal and name not in stage["runs"],
        "duplicate or changed seal",
    )
    meta = dict(
        prereg=seal,
        script=filehash(sys.argv[0]),
        started_ns=time.time_ns(),
        torch=str(torch.__version__),
        cuda=torch.version.cuda,
        env=env,
        state="RUNNING",
    )
    stage["runs"][name] = meta
    write(path, stage)
    board = out = None
    signal.signal(signal.SIGTERM, handle_term)
    try:
        torch.set_num_threads(3)
        torch.use_deterministic_algorithms(True)
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        torch.cuda.set_device(0)
        torch.cuda.init()
        torch.empty(1, device="cuda:0")
        torch.cuda.reset_peak_memory_stats(0)
        torch.cuda.set_per_process_memory_fraction(0.74, 0)
        meta.update(
            device=torch.cuda.get_device_name(0),
            tf32=torch.backends.cuda.matmul.allow_tf32
            or torch.backends.cudnn.allow_tf32,
        )
        need(meta["device"] == pre["device"] and not meta["tf32"], "device or TF32")
        board = Board()
        board.start()
        out = fn(board, pre)
        torch.cuda.synchronize()
        need(name != "FAULT", "missing injected exception")
        write(name + ".json", out)
        meta.update(state="RECORDED", result=filehash(name + ".json"))
    except BaseException as exc:
        # Never propagate the original exception into the finally block.
        expected = name == "FAULT" and type(exc) is InjectedFault
        meta.update(
            state="EXPECTED_FAULT" if expected else "ERROR",
            error="".join(traceback.format_exception(exc)),
        )
        release_exception(exc)
    finally:
        out = None
        try:
            meta.update(flushed_ns=time.time_ns())
            write(path, stage)
            if board is not None:
                board.close()
                write(
                    name + ".power.json",
                    dict(meters=board.meters, continuous_ns_mW_bytes=board.trace),
                )
                meta.update(
                    peak_nvml=max(x[2] for x in board.trace),
                    trace=filehash(name + ".power.json"),
                    failed_intervals=len(board.errors),
                    intervals=len(board.meters),
                )
        finally:
            board = None
            if torch.cuda.is_initialized():
                meta.update(
                    peak_allocated=torch.cuda.max_memory_allocated(),
                    peak_reserved=torch.cuda.max_memory_reserved(),
                )
                cleanup()
                meta.update(cleanup_bytes=torch.cuda.memory_allocated())
            meta.update(teardown_ns=time.time_ns())
            write(path, stage)
            print(name, meta, flush=True)
            need(
                meta.get("cleanup_bytes") == 0
                and max(meta["peak_reserved"], meta.get("peak_nvml", 0)) < LIMIT,
                "CUDA cleanup",
            )
    need(
        meta["state"] in ("RECORDED", "EXPECTED_FAULT"), meta.get("error", "incomplete")
    )
