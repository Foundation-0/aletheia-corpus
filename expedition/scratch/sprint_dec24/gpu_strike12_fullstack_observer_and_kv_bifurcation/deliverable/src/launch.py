import gc
import importlib
import os
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import csv
import gzip
import time

import torch
from data import check, save
from telemetry import Sample, Sampler, DISCLAIMER


def release():
    gc.collect()
    torch.cuda.synchronize()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    n = torch.cuda.memory_allocated()
    print("post_cleanup_allocated_bytes", n)
    check(n == 0, "live CUDA allocations")
    return n


from meter import aggregate

def run():
    check(os.environ["HF_HUB_OFFLINE"]=="1" and os.environ["CUDA_VISIBLE_DEVICES"]=="0","offline")
    name=sys.argv[1]
    check(name in ("depth","lens","pilot"),"stage")
    uuid=subprocess.check_output([os.environ["GPU_SMI"],"--id=0","--query-gpu=uuid","--format=csv,noheader"],text=True).strip()
    with tempfile.TemporaryDirectory() as td:
        os.environ["NATIVE_LIB"]=td+"/kernels.so"
        if name!="pilot":
            subprocess.run([str(Path(__file__).with_name("build.sh")),os.environ["NATIVE_LIB"],name,"final"],check=True)
        torch.cuda.set_device(0)
        torch.cuda.init()
        props=torch.cuda.get_device_properties(0)
        check((props.major,props.minor)==(8,6) and "3080" in props.name,props.name)
        torch.cuda.set_per_process_memory_fraction(4700*2**20/props.total_memory)
        torch.cuda.reset_peak_memory_stats()
        torch.set_float32_matmul_precision("highest")
        torch.manual_seed(20261226)
        failure=None
        with Sampler(uuid) as s:
            s.windows=[]
            s.tokens=0
            try:
                report=importlib.import_module(name).run(s)
            except BaseException:
                failure=traceback.format_exc()
                print(failure)
            peak=torch.cuda.max_memory_allocated()/2**20
            cleanup=release()
            s.through(time.monotonic())
        board=max(r.memory_mib for r in s.samples)
        print("peak MiB",peak,board)
        check(not failure and board<=5939,"stage failed")
        with gzip.open(name+".csv.gz","wt") as f:
            writer=csv.writer(f)
            writer.writerow(Sample._fields)
            writer.writerows(s.samples)
        info=dict(disclaimer=DISCLAIMER,board=props.name,sm=86,torch=str(torch.__version__),cuda=torch.version.cuda,
                  cleanup_bytes=cleanup,nvml_peak_mib=board,pytorch_peak_mib=peak,monitor_samples=len(s.samples),
                  timed=s.windows,**aggregate(s.windows))
        print(name,aggregate(s.windows))
        save(name+".json",report)
        save(name+".nvml.json",info)
        check(info["min_hz"]>=99 and info["max_gap_ms"]<=50,"telemetry")
if __name__=="__main__":
    run()
