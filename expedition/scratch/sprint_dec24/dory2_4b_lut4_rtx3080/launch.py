import sys,os,gc,subprocess,importlib,traceback
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import torch
from analyse import require as check, write as save
from telemetry import Sampler,Sample,ENERGY_STATUS
def release():
    gc.collect()
    torch.cuda.synchronize()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    n=torch.cuda.memory_allocated()
    print('post_cleanup_allocated_bytes',n)
    check(n==0,'live CUDA allocations')
    return n
def run():
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and os.getenv('CUDA_VISIBLE_DEVICES')=='0','guard')
    uuid=subprocess.check_output(['nvidia-smi','--id=0','--query-gpu=uuid','--format=csv,noheader'],text=True).strip()
    cmd,mode=sys.argv[1:3]
    failure=None
    with Sampler(uuid) as s:
        try:
            torch.cuda.set_device(0)
            torch.cuda.init()
            torch.cuda.reset_peak_memory_stats(0)
            props=torch.cuda.get_device_properties(0)
            check('RTX 3080' in props.name and props.major==8 and props.minor==6,props.name)
            torch.set_float32_matmul_precision('highest')
            torch.manual_seed(20261226)
            with torch.inference_mode():
                importlib.import_module(cmd).run(s,mode)
        except BaseException:
            failure=traceback.format_exc()
            print(failure)
        finally:
            peak=torch.cuda.max_memory_allocated()
            n=release()
    save(f"{cmd}-{mode}.nvml.json",dict(energy_power_status=ENERGY_STATUS,target_hz=100,columns=Sample._fields,
        gpu=props.name,peak_allocated=peak,cleanup_bytes=n,samples=s.samples,success=failure is None))
    if failure: sys.exit(1)
if __name__=="__main__": run()
