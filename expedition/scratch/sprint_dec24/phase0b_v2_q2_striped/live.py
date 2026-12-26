"""Only entry point for real CUDA execution."""
import ctypes as ct
import gc
import json
import os
from pathlib import Path
import subprocess
import sys
import threading
import time
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
from logic import ROOT, SEED, sha


if (not sys.flags.isolated or not sys.dont_write_bytecode or sys.argv[1:] not in (["probe"], ["quality"], ["speed"], ["test"])
        or Path(sys.executable) != Path.home()/".venvs/aletheia-gpu/bin/python3"
        or os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1"
        or os.environ.get("CUDA_VISIBLE_DEVICES") != "0"
        or os.environ.get("HF_HUB_OFFLINE") != "1"):
    raise RuntimeError("use run.sh")

import torch
import triton
HW_FAULT = 0xc8
class Memory(ct.Structure):
    _fields_ = [("version", ct.c_uint)] + [
        (name, ct.c_ulonglong) for name in ("total", "reserved", "free", "used")]




class Monitor:
    def __init__(self):
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.device = ct.c_void_p()
        self.check(self.lib.nvmlInit_v2())
        self.check(self.lib.nvmlDeviceGetHandleByIndex_v2(0, ct.byref(self.device)))
        self.events = ct.c_void_p()
        self.check(self.lib.nvmlEventSetCreate(ct.byref(self.events)))
        self.check(self.lib.nvmlDeviceRegisterEvents(self.device,ct.c_ulonglong(8),self.events))
        self.xids = []
        self.stop = threading.Event()
        self.samples = []
        self.error = None
        self.pause_until = 0.
        self.thread = threading.Thread(target=self.loop, daemon=True)
        self.thread.start()

    @staticmethod
    def check(rc):
        if rc:
            raise RuntimeError(f"NVML {rc}")

    def get(self, name, *args, dtype=ct.c_uint):
        value = dtype()
        if dtype is Memory:
            value.version = ct.sizeof(Memory) | (2 << 24)
        self.check(getattr(self.lib, "nvmlDeviceGet"+name)(self.device, *args, ct.byref(value)))
        return value.used if dtype is Memory else value.value

    def energy(self):
        return self.get("TotalEnergyConsumption",dtype=ct.c_ulonglong)

    def loop(self):
        try:
            while True:
                data = (ct.c_ulonglong*16)()
                rc = self.lib.nvmlEventSetWait_v2(self.events,ct.byref(data),0)
                if rc != 10:
                    self.check(rc)
                    self.xids.append(list(data)[:3])
                    raise RuntimeError("NVML Xid")
                temp = self.get("Temperature", 0)
                power = self.get("PowerUsage") / 1000
                mem = self.get("MemoryInfo_v2", dtype=Memory) / 2**20
                flags = self.get("CurrentClocksThrottleReasons", dtype=ct.c_ulonglong)
                self.samples.append((time.monotonic_ns(), temp, power, mem, flags))
                if flags & HW_FAULT or temp >= 78:
                    self.pause_until = time.monotonic() + 3
                if flags & 0x80 or temp >= 83 or temp <= 0 or power <= 0:
                    raise RuntimeError(f"NVML interlock {self.samples[-1]}")
                if self.stop.wait(.02):
                    break
        except BaseException as e:
            self.error = e

    def wait(self):
        while not self.samples or self.pause_until > time.monotonic():
            if self.error:
                raise RuntimeError("NVML sampling failure") from self.error
            time.sleep(.05)
        if self.error:
            raise RuntimeError("NVML sampling failure") from self.error

    def close(self, d):
        self.stop.set()
        self.thread.join()
        self.check(self.lib.nvmlEventSetFree(self.events))
        d["nvml_xids"] = self.xids
        self.check(self.lib.nvmlShutdown())
        d["nvml_columns"] = ["monotonic_ns", "C", "W", "MiB", "throttle"]
        d["samples"] = self.samples
        d["peaks"] = [max(x[i] for x in self.samples) for i in (1, 2, 3)]
        d["slowdowns"] = sum(bool(s[-1] & HW_FAULT) for s in self.samples)


def main():
    gate = sys.argv[1]
    start = time.time()
    files = [ROOT/name for name in ("run.sh","live.py","logic.py","model.py","kernels_v5.py","ptq.py","quality.py")]
    files += [ROOT/name for name in ("kernels.py","bench.py")] if gate in ("speed","test") else []
    files = [p for p in files if p.exists()] + [ROOT.parents[2]/"scripts/host_resource_guard.py"]
    d = dict(gate=gate, seed=SEED, start=start, torch=str(torch.__version__), triton=triton.__version__,
             cuda=torch.version.cuda, sources={str(p):sha(p) for p in sorted(files)})
    mon = Monitor()
    try:
        mon.wait()
        torch.set_num_threads(3)
        torch.manual_seed(SEED)
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction = False
        dev = torch.cuda.get_device_properties(0)
        d.update(device=dev.name, total_mib=dev.total_memory/2**20)
        print(dev.name, d["total_mib"], flush=True)
        if "3080" not in dev.name or (dev.major, dev.minor) != (8,6):
            raise RuntimeError("wrong device")
        d["sms"] = dev.multi_processor_count
        print("SMs",d["sms"],flush=True)
        if gate != "quality":
            d["mJ"] = mon.energy()
            print("NVML mJ",d["mJ"],flush=True)
        if gate != "probe":
            if gate == "quality":
                from quality import run
            else:
                from bench import run
            with torch.inference_mode(), torch.cuda.stream(torch.cuda.Stream()):
                run(mon, d)
    except BaseException as exc:
        d["error"] = traceback.format_exc()
        traceback.clear_frames(exc.__traceback__)
        raise
    finally:
        if torch.cuda.is_initialized():
            torch.cuda.synchronize()
            gc.collect()
            torch._C._cuda_clearCublasWorkspaces()
            torch.cuda.empty_cache()
        d.update(allocated_exit=torch.cuda.memory_allocated(), peak_torch=torch.cuda.max_memory_allocated())
        mon.close(d)
        logs = subprocess.check_output(["journalctl", "-k", "--since", "@"+str(int(start)),
                                        "--no-pager", "-o", "cat"], text=True)
        d["xids"] = [line for line in logs.splitlines() if "NVRM" in line and "Xid" in line]
        d["seconds"] = time.time()-start
        out = ROOT / (gate + (".failed" if "error" in d else "") + ".json")
        out.write_text(json.dumps(d, allow_nan=False, separators=(",", ":"))+"\n")
        print("peak C W MiB", d["peaks"], "exit", d["allocated_exit"], "Xids", d["xids"],
              "seconds", d["seconds"], flush=True)
        if torch.cuda.memory_allocated() != 0:
            raise RuntimeError("CUDA memory leak")
        if mon.error:
            raise RuntimeError("NVML sampling failure") from mon.error
        if d["xids"]:
            raise RuntimeError("Xid detected")


main()
