"""Run from this directory. No CUDA runtime. Only read-only hardware APIs."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import ctypes as ct
import hashlib
import json
import platform
import random
import resource
import runpy
import subprocess
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ["TMPDIR"] = str(ROOT)
api = runpy.run_path("sensor_woodbury_mcp.py")
ACTIONS = api["ACTIONS"]
TRACE = Path("host_sensor_trace.json")
SYS = Path("/sys/class")
RAPL = SYS / "powercap/intel-rapl-mmio:0"
CPU = SYS / "thermal/thermal_zone7/temp"
RAW = time.CLOCK_MONOTONIC_RAW
SMI = ("power.draw,temperature.gpu,clocks.sm,clocks.mem,utilization.gpu,"
       "utilization.memory,memory.used,memory.total,clocks_event_reasons.active")
CMD = ["nvidia-smi", "-i", "0", "--query-gpu="+SMI, "--format=csv,noheader,nounits"]


def now():
    return time.clock_gettime_ns(RAW)


def read(p):
    return p.read_text().strip()


def number(p):
    return int(read(p))


def sample(fn):
    t = now()
    value = fn()
    return [t, now()-t, value]


def cool():
    for _ in range(100):
        if number(CPU) < 98000:
            return
        time.sleep(.2)
    raise RuntimeError("package remains hot, stopped")


def jit():
    subprocess.run(["gcc", "-march=native", "-O3", "-fPIC", "-shared", "-Wall",
                    "-Wextra", "kernel.c", "-o", "bench.so"], check=True)
    lib = ct.CDLL("./bench.so")
    lib.setup.restype = None
    lib.setup()
    for tier in range(4):
        cool()
        for tile, rank in ACTIONS:
            lib.run(tier, tile, rank)
            if lib.errors(tier):
                raise ArithmeticError("kernel results differ")
        time.sleep(.04)
    return lib


class Util(ct.Structure):
    _fields_ = [("gpu", ct.c_uint), ("bus", ct.c_uint)]


class Mem(ct.Structure):
    _fields_ = [("version",ct.c_uint)]+[(s, ct.c_ulonglong) for s in ("total", "reserved", "free", "used")]


def nvml():
    nv = ct.CDLL("libnvidia-ml.so.1")
    dev = ct.c_void_p()

    def checked(code):
        if code:
            raise OSError("NVML status %d" % code)

    checked(nv.nvmlInit_v2())
    checked(nv.nvmlDeviceGetHandleByIndex_v2(0, ct.byref(dev)))
    name = ct.create_string_buffer(128)
    checked(nv.nvmlDeviceGetName(dev, name, len(name)))

    def bind(fn, kind=ct.c_uint, args=(), fields=()):
        call = getattr(nv, "nvmlDeviceGet"+fn)

        def poll():
            x = kind()
            if kind is Mem:
                x.version = ct.sizeof(Mem) | (2 << 24)
            checked(call(dev, *args, ct.byref(x)))
            return [getattr(x, k) for k in fields] if fields else x.value
        return poll
    return nv, name.value.decode(), {
        "gpu_W": bind("PowerUsage"), "gpu_C": bind("Temperature", args=(0,)),
        "sm": bind("ClockInfo", args=(1,)), "memclk": bind("ClockInfo", args=(2,)),
        "util": bind("UtilizationRates", Util, fields=("gpu", "bus")),
        "vram": bind("MemoryInfo_v2", Mem, fields=("used", "total", "free", "reserved")),
        "throttle": bind("CurrentClocksThrottleReasons", ct.c_ulonglong)}


def inventory(gpu):
    paths, errors, polls, meta = {}, {}, {}, {}
    for d in sorted((SYS/"thermal").glob("thermal_zone*")):
        paths[d.name] = d/"temp"
        meta[d.name] = read(d/"type")
    for d in sorted((SYS/"thermal").glob("cooling_device*")):
        paths[d.name] = d/"cur_state"
        meta[d.name] = read(d/"type")
    for d in sorted((SYS/"hwmon").glob("hwmon*")):
        for p in sorted(d.iterdir()):
            if p.name.endswith(("_input", "_average", "_alarm")):
                k = d.name+"/"+p.name
                paths[k] = p
                label = d/(p.name.split("_")[0]+"_label")
                meta[k] = read(d/"name")+(" "+read(label) if label.exists() else "")
    for p in sorted((SYS/"powercap").glob("intel-rapl*/energy_uj")):
        paths[p.parent.name] = p
    for k, p in list(paths.items()):
        try:
            number(p)
        except (OSError, ValueError) as ex:
            errors[str(p)] = str(ex)
            del paths[k]
            continue
        polls[k] = lambda p=p: number(p)
    if paths.pop("intel-rapl-mmio:0") != RAPL/"energy_uj" or paths["thermal_zone7"] != CPU:
        raise RuntimeError("host changed")
    del polls["intel-rapl-mmio:0"]
    paths["pkg_W"] = RAPL/"energy_uj"
    for k in ("cpu", "memory", "io", "meminfo"):
        paths[k] = Path("/proc")/("meminfo" if k == "meminfo" else "pressure/"+k)
        polls[k] = lambda p=paths[k]: read(p)
    paths.update({k:"NVML/"+k for k in gpu})
    paths["smi"] = " ".join(CMD)
    for k in ("touch", "chase", "scan"):
        paths[k] = "CLOCK_MONOTONIC_RAW/"+k
    return polls, dict(paths={k:str(v) for k,v in paths.items()}, errors=errors, labels=meta)


def energy():
    return number(RAPL/"energy_uj")


def workload(lib, tier, config):
    tile, rank = ACTIONS[config]
    start = sample(energy)
    t = now()
    check = [lib.run(tier, tile, rank) for _ in range(4)]
    elapsed = now()-t
    return dict(start=start, end=sample(energy), ns=elapsed, t=t, check=check)


def capture(lib, tier, loaded, polls, gpu):
    # The paired energy counter brackets an existing idle/work interval.
    # Polling charges both reads. The interval itself is recorded separately.
    events = []
    stop = threading.Event()

    def pulse():
        end = now()+28_000_000
        while now()<end and not stop.is_set():
            t = now()
            lib.run(tier, *ACTIONS[0])
            events.append([t, now()-t])
            if number(CPU) >= 98000:
                break

    worker = threading.Thread(target=pulse)
    cool()
    start = sample(energy)
    if loaded:
        worker.start()
    try:
        time.sleep(.005)
        end = sample(energy)
        obs = {"thermal_zone7":sample(polls["thermal_zone7"])}
        obs.update({k:sample(fn) for k, fn in gpu.items()})
        obs.update({k:sample(fn) for k, fn in polls.items() if k not in obs})
        obs["smi"] = sample(lambda:subprocess.check_output(CMD, text=True, timeout=3).strip())
    finally:
        stop.set()
        if loaded:
            worker.join()
    obs["pkg_W"] = [start[0], start[1]+end[1], [start, end]]
    for k in ("touch","chase","scan"):
        fn = getattr(lib, k)
        obs[k] = sample(fn if k=="scan" else lambda:fn(tier))
    return obs, events


def main():
    if read(CPU.parent/"type") != "x86_pkg_temp" or read(RAPL/"name")!="package-0":
        raise RuntimeError("this collector requires the original host layout")
    limit = 1024**3
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    cool()
    lib = jit()
    nv, name, gpu = nvml()
    try:
        polls, catalog = inventory(gpu)
        host = dict(gpu=name, cpu=next(line.split(":")[1].strip() for line in
                    read(Path("/proc/cpuinfo")).splitlines() if line.startswith("model name")),
                    kernel=platform.release(), cache=[read(p/"size") for p in sorted(
                    Path("/sys/devices/system/cpu/cpu0/cache").glob("index*"))],
                    crit=number(SYS/"hwmon/hwmon9/temp1_crit"),
                    pl1=number(RAPL/"constraint_0_power_limit_uw"),
                    wrap=number(RAPL/"max_energy_range_uj"))
        rows = []
        trace = dict(version=1, utc_ns=time.time_ns(), raw_ns=now(), host=host,
                     catalog=catalog, actions=ACTIONS, rows=rows, split=[64,96,160],
                     smi_fields=SMI, collector_sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                     kernel_sha=hashlib.sha256(Path("kernel.c").read_bytes()).hexdigest())
        rng = random.Random(324)
        for block in range(20):
            cases = [(i,b) for i in range(4) for b in (False, True)]
            rng.shuffle(cases)
            if len(rows)==64:
                model = api["fit"](trace)
            if len(rows)==96:
                controller = api["policy"](model, "woodbury_mcp")
            for tier, loaded in cases:
                time.sleep(.075)
                obs, events = capture(lib, tier, loaded, polls, gpu)
                row = dict(tier=tier, loaded=loaded, obs=obs, pulse=events)
                order = list(range(len(ACTIONS)))
                rng.shuffle(order)
                if len(rows)>=96:
                    t = now()
                    decision = controller(row)
                    row["control_ns"] = now()-t
                    row["live"] = decision
                    # Execute the chosen path at a uniformly random panel position.
                    order.remove(decision["action"])
                    order.insert(rng.randrange(len(order)+1), decision["action"])
                row["panel"] = {}
                for action in order:
                    cool()
                    row["panel"][str(action)] = workload(lib, tier, action)
                row["post"] = {k:sample(fn) for k, fn in
                               (("temp",lambda:number(CPU)),("gpu_W",gpu["gpu_W"]),("vram",gpu["vram"]))}
                rows.append(row)
            print(len(rows), "windows", rows[-1]["post"]["temp"][2]/1000, "C", flush=True)
        trace["exit_vram"] = sample(gpu["vram"])
        trace["peak_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    finally:
        nv.nvmlShutdown()
    data = (json.dumps(trace, allow_nan=False, separators=(",",":"))+"\n").encode()
    pending = TRACE.with_suffix(".tmp")
    pending.write_bytes(data)
    pending.replace(TRACE)
    digest = hashlib.sha256(data).hexdigest()+"  "+TRACE.name+"\n"
    TRACE.with_suffix(".sha256").write_text(digest)
    print(digest.strip())


if __name__ == "__main__":
    main()
