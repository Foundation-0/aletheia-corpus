"""One guarded worker. Parent records device memory after the CUDA context exits."""
import gc
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
TRACE = ROOT/"replay_v4.json"
TMP = ROOT/".worker_v4.json"
SOURCES = ["live_v4.py","run_v4.sh","kernels_v4.py","bench_v4.py","qwen_v4.py",
           "qwen_v3.py","kernels_v3.py","telemetry_v3.py","replay_v3.json",
           "PREREG_LPI325D_REAL_QWEN_SWIGLU_GPU_V4.md","SOP27_WHY_PEEL_GPU_ASYNC_MCP_V3.md"]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def write(p,d):
    t = p.with_suffix(".new")
    t.write_text(json.dumps(d,separators=(",",":"),allow_nan=False)+"\n")
    t.replace(p)


def supervise():
    if TRACE.exists() or TMP.exists():
        raise RuntimeError("existing run")
    start = time.monotonic()
    code = -1
    try:
        code = subprocess.run([sys.executable,"-I","-B",__file__,"--worker"],timeout=408).returncode
    finally:
        for _ in range(20):
            post = float(subprocess.check_output(["nvidia-smi","-i","0","--query-gpu=memory.used",
                         "--format=csv,noheader,nounits"],text=True,timeout=2).strip())
            if post<50:
                break
            time.sleep(.1)
        d = json.loads(TMP.read_bytes()) if TMP.exists() else {}
        d.update(post_exit_mib=post,worker_seconds=time.monotonic()-start,rc=code)
        write(TRACE,d)
        TRACE.with_suffix(".sha256").write_text(f"{sha(TRACE)}  {TRACE.name}\n")
        TMP.unlink(missing_ok=True)
        print("post-exit MiB",post,"rc",code,"seconds",d["worker_seconds"],sha(TRACE),flush=True)
        if code or post>=50 or d.get("allocated_exit")!=0:
            raise RuntimeError("worker or cleanup failure")


def worker():
    import torch
    import triton
    import telemetry_v3
    from qwen_v4 import split_data
    from bench_v4 import run
    # Controller stores the low regime bit, preserving the V3 posterior and interlocks.
    telemetry_v3.REGIMES = (35,25)
    d = dict(schema=4,seed=3254,sources={f:sha(ROOT/f) for f in SOURCES},corpus=split_data(),
             torch=str(torch.__version__),triton=triton.__version__,cuda=torch.version.cuda,
             columns="arm graph word start_ns stop_ns read_ns event_ms".split())
    torch.set_num_threads(3)
    torch.backends.cuda.matmul.allow_tf32=False
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    with telemetry_v3.Telemetry() as mon:
        def save():
            d.update(samples=mon.ring.copy(),sensors=mon.meta)
            write(TMP,d)
        try:
            torch.cuda.init()
            torch.cuda.set_device(0)
            dev = torch.cuda.get_device_properties()
            if (dev.major,dev.minor)!=(8,6) or "3080" not in dev.name:
                raise RuntimeError(dev.name)
            d.update(device=dev.name,sm=86,sms=dev.multi_processor_count)
            print(dev.name,d["torch"],d["triton"],flush=True)
            torch.manual_seed(d["seed"])
            with torch.inference_mode(),torch.cuda.stream(torch.cuda.Stream()):
                run(mon,d,save)
        except Exception as exc:
            traceback.clear_frames(exc.__traceback__)
            d["error"] = traceback.format_exc()
            raise
        finally:
            if torch.cuda.is_initialized():
                torch.cuda.synchronize()
                gc.collect()
                torch._C._cuda_clearCublasWorkspaces()
                torch.cuda.empty_cache()
                d.update(allocated_exit=torch.cuda.memory_allocated(),
                         peak_mib=torch.cuda.max_memory_allocated()/2**20,
                         reserved_mib=torch.cuda.max_memory_reserved()/2**20)
                print("exit B, peak MiB",d["allocated_exit"],d["peak_mib"],flush=True)
            save()
    save()


if __name__=="__main__":
    if (not sys.flags.isolated or not sys.dont_write_bytecode
            or Path(sys.executable)!=Path.home()/".venvs/aletheia-gpu/bin/python3"
            or os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE")!="1"
            or os.environ.get("HF_HUB_OFFLINE")!="1"
            or os.environ.get("PYTHONDONTWRITEBYTECODE")!="1"
            or os.environ.get("PYTORCH_CUDA_ALLOC_CONF")!="expandable_segments:True"):
        raise RuntimeError("use run_v4.sh")
    if sys.argv[1:]==["--worker"]:
        worker()
    elif sys.argv[1:]==["--live"]:
        supervise()
    else:
        raise RuntimeError("use run_v4.sh")
