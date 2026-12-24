"""LPI-325c. Single guarded worker or isolated --cpu-replay."""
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
TRACE = ROOT/"replay_v3.json"
TMP = ROOT/".worker_v3.json"
SOURCES = ["gpu_hardware_mcp_v3.py","telemetry_v3.py","kernels_v3.py","bench_v3.py","qwen_v3.py",
           "PREREG_LPI325C_REAL_LLM_GPU_V3.md","SOP27_WHY_PEEL_GPU_ASYNC_MCP_V2.md"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path,data):
    temp = path.with_suffix(".new")
    temp.write_text(json.dumps(data,separators=(",",":"),allow_nan=False)+"\n")
    temp.replace(path)


def supervise():
    if TRACE.exists() or TMP.exists():
        raise RuntimeError("existing V3 data")
    start = time.monotonic()
    try:
        proc = subprocess.run([sys.executable,"-I","-B",__file__,"--worker"],timeout=409)
    finally:
        for _ in range(20):
            post = float(subprocess.check_output(["nvidia-smi","-i","0","--query-gpu=memory.used",
                              "--format=csv,noheader,nounits"],text=True,timeout=2).strip())
            if post < 50:
                break
            time.sleep(.1)
        print("post-exit MiB",post,flush=True)
    data = json.loads(TMP.read_bytes())
    data.update(post_exit_mib=post,worker_seconds=time.monotonic()-start,rc=proc.returncode)
    write(TRACE,data)
    TMP.unlink()
    TRACE.with_suffix(".sha256").write_text(f"{sha(TRACE)}  {TRACE.name}\n")
    print(sha(TRACE),data["worker_seconds"],flush=True)
    if proc.returncode or post>=50 or data.get("allocated_exit")!=0:
        raise RuntimeError("worker or cleanup failure")


def worker():
    os.environ["TRITON_DEFAULT_FP_FUSION"]="1"
    import torch
    import triton
    from telemetry_v3 import Telemetry
    from bench_v3 import synthetic
    from qwen_v3 import corpus,real
    data = dict(schema=3,seed=324,sources={f:sha(ROOT/f) for f in SOURCES},corpus=corpus(),
                torch=str(torch.__version__),triton=triton.__version__,cuda=torch.version.cuda,
                columns="arm start_ns stop_ns event_ms read_ns word regime command".split())
    torch.set_num_threads(3)
    torch.backends.cuda.matmul.allow_tf32=False
    torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
    with Telemetry() as mon:
        def save():
            data.update(samples=mon.ring.copy(),sensors=mon.meta)
            write(TMP,data)
        try:
            torch.cuda.init()
            torch.cuda.set_device(0)
            dev = torch.cuda.get_device_properties()
            if (dev.major,dev.minor)!=(8,6) or "3080" not in dev.name:
                raise RuntimeError(dev.name)
            data.update(device=dev.name,sm=86,sms=dev.multi_processor_count)
            print(dev.name,data["torch"],data["triton"],flush=True)
            torch.manual_seed(324)
            with torch.inference_mode(),torch.cuda.stream(torch.cuda.Stream()):
                synthetic(mon,data)
                gc.collect()
                torch.cuda.empty_cache()
                data["synthetic_peak_mib"] = torch.cuda.max_memory_allocated()/2**20
                save()
                torch.manual_seed(325)
                real(mon,data,save)
        except Exception as exc:
            traceback.clear_frames(exc.__traceback__)
            data["error"] = traceback.format_exc()
            raise
        finally:
            if torch.cuda.is_initialized():
                torch.cuda.synchronize()
                gc.collect()
                torch._C._cuda_clearCublasWorkspaces()
                torch.cuda.empty_cache()
                data.update(allocated_exit=torch.cuda.memory_allocated(),
                            peak_mib=torch.cuda.max_memory_allocated()/2**20,
                            reserved_mib=torch.cuda.max_memory_reserved()/2**20)
                print("exit B, peak MiB",data["allocated_exit"],data["peak_mib"],flush=True)
            save()
    save()


def main():
    if not sys.flags.isolated or not sys.dont_write_bytecode:
        raise RuntimeError("use -I -B")
    if sys.argv[1:]==["--cpu-replay"]:
        if os.environ.get("CUDA_VISIBLE_DEVICES")!="" or os.environ.get("HF_HUB_OFFLINE")!="1":
            raise RuntimeError("hide CUDA and set offline mode")
        from audit_v3 import replay
        replay(TRACE)
        return
    if (Path(sys.executable)!=Path.home()/".venvs/aletheia-gpu/bin/python3"
            or os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE")!="1"
            or os.environ.get("HF_HUB_OFFLINE")!="1"
            or os.environ.get("PYTHONDONTWRITEBYTECODE")!="1"
            or os.environ.get("PYTORCH_CUDA_ALLOC_CONF")!="expandable_segments:True"):
        raise RuntimeError("use run_v3.sh")
    if sys.argv[1:]==["--worker"]:
        worker()
    elif sys.argv[1:]==["--live"]:
        supervise()
    else:
        raise RuntimeError("choose --live or --cpu-replay")


if __name__=="__main__":
    main()
