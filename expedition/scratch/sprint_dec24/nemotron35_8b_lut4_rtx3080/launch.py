"""GPU entry point. Use via host_resource_guard.py with the command in the receipt."""
import sys, os, gc, subprocess, importlib, time, threading
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import HERE, check, torch, save
from telemetry import Sampler, ENERGY_STATUS

def observe(process, readings):
    for line in process.stdout:
        if line.strip().isdigit():
            readings.append(int(line.strip()))

def main():
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and os.getenv('CUDA_VISIBLE_DEVICES')=='0','guard')
    check(os.getenv('OMP_NUM_THREADS')=='4' and os.getenv('PYTORCH_CUDA_ALLOC_CONF')=='expandable_segments:True','environment')
    uuid = subprocess.check_output(['nvidia-smi','--id=0','--query-gpu=uuid','--format=csv,noheader'],text=True,timeout=10).strip()
    module, arm = sys.argv[1:3]
    samples = []
    smi = subprocess.Popen(['timeout','1800','nvidia-smi','--id=0','--query-gpu=memory.used','--format=csv,noheader,nounits','--loop-ms=200'],text=True,stdout=subprocess.PIPE)
    reader = threading.Thread(target=observe,args=(smi,samples),daemon=True)
    reader.start()
    try:
        with Sampler(uuid) as s:
            props = torch.cuda.get_device_properties(0)
            check('RTX 3080 Laptop' in props.name and (props.major,props.minor)==(8,6),props.name)
            torch.cuda.set_per_process_memory_fraction(0.72,0)
            torch.set_float32_matmul_precision('highest')
            torch.manual_seed(20261227)
            print(module,arm,props.name,'initial NVML MiB',s.samples[0].memory_mib)
            with torch.inference_mode():
                importlib.import_module(module).run(s,arm)
            gc.collect()
            torch.cuda.synchronize()
            torch._C._cuda_clearCublasWorkspaces()
            torch.cuda.empty_cache()
            torch.cuda.synchronize()
            check(torch.cuda.memory_allocated()==0,'live CUDA allocation at cleanup')
    finally:
        smi.terminate()
        smi.wait(timeout=10)
        reader.join(timeout=3)
    record=dict(gpu=props.name,sm=86,energy_power_status=ENERGY_STATUS,
        peak_allocated_mib=torch.cuda.max_memory_allocated()/2**20,peak_reserved_mib=torch.cuda.max_memory_reserved()/2**20,
        peak_nvml_mib=max(x.memory_mib for x in s.samples),peak_nvidia_smi_mib=max(samples),
        nvidia_smi_interval_ms=200,nvidia_smi_samples=len(samples),nvml_samples=len(s.samples),
        min_available_gib=s.min_kib/2**20,cleanup_bytes=torch.cuda.memory_allocated(),
        duration_s=s.samples[-1].t-s.samples[0].t)
    check(max(record['peak_nvml_mib'],record['peak_nvidia_smi_mib'])<6656,'VRAM cap')
    save(HERE/f'{module}-{arm}.resource.json',record)
    print(record)
if __name__=='__main__': main()
