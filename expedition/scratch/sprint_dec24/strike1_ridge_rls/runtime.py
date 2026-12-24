from pathlib import Path
import os, time, threading, json, itertools, gc, hashlib
from device import Device
import torch as t
root=Path(__file__).resolve().parent
seeds=[17,29,43]
rhos=[0.,.8,.95]
def save(name,data):
    p=root/(name+'.json')
    temp=p.with_suffix('.json.partial')
    temp.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    temp.replace(p)

def sync():
    t.cuda.synchronize()
    return time.perf_counter()

def clean():
    gc.collect()
    t.cuda.empty_cache()
    sync()

class Meter:
    def __init__(self):
        self.dev=Device()
        if 'RTX 3080 Laptop' not in self.dev.name or os.getenv('CUDA_VISIBLE_DEVICES')!='0':
            raise RuntimeError(self.dev.name)
        t.set_num_threads(2)
        t.cuda.set_per_process_memory_fraction(.69)
        t.backends.cuda.matmul.allow_tf32=False
        t.backends.cudnn.allow_tf32=False
        self.events=[]
        self.stop=threading.Event()
        self.thread=threading.Thread(target=self.poll,daemon=True)
        self.begin=time.time()
        self.start=self.mark()
        self.thread.start()

    def poll(self):
        try:
            while not self.stop.wait(.025):
                s=self.dev.sample()
                if s[2]>=7400*2**20 or s[1]<=0: raise RuntimeError('NVML cap')
                self.events.append(s)
        except Exception:
            os._exit(70)

    def mark(self):
        sync()
        return self.dev.sample()

    def summary(self,start,save_samples=False):
        end=self.mark()
        rows=[start]+[e for e in self.events if start[0]<e[0]<end[0]]+[end]
        sec=(end[0]-start[0])*1e-9
        j=sum((b[0]-a[0])*(a[1]+b[1])*5e-13 for a,b in itertools.pairwise(rows))
        d=dict(seconds=sec,nvml_avg_power_w=j/sec,energy_j=j,peak_vram_mb=max(a[2] for a in rows)/2**20,
            samples=len(rows),peak_allocated_mib=t.cuda.max_memory_allocated()/2**20)
        if save_samples: d['trace_ns_mW_bytes']=rows
        return d

    def finish(self,name,data):
        clean()
        self.stop.set()
        self.thread.join()
        d=self.summary(self.start,True)
        save(name+'_nvml',d.pop('trace_ns_mW_bytes'))
        data.update(device=self.dev.name,torch=t.__version__,cuda=t.version.cuda,started_unix=self.begin,finished_unix=time.time(),
            nvml=d,memory_units='MiB, NVML v1 includes reserved memory',weights=0,
            source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in root.glob('*.py')})
        print(name,d,flush=True)
        save(name,data)
