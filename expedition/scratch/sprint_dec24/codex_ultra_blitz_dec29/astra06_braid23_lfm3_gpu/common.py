from pathlib import Path
import ctypes as C, threading, time, json, gc, sys, hashlib, os, subprocess
import torch
ROOT=Path(__file__).resolve().parent
H=Path.home()
sys.path.insert(0,str(ROOT/'kernel'))
import runtime as rt
REL=H/'hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2'
BASE=H/'.cache/strike18-lfm3/A.safetensors'
TEACH=H/'.cache/huggingface/hub/models--LiquidAI--LFM3-1.7B/snapshots/f72dfe953f534820b0cbbbff63b003fd2d43ced5'
R=ROOT/'receipts'
PRE=json.loads((ROOT/'PREREGISTRATION.json').read_text())
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def check(test,msg):
    if not test: raise ValueError(msg)
def dump(p,data):
    tmp=p.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,allow_nan=False,sort_keys=True,separators=(',',':'))+'\n')
    tmp.replace(p)
def plan(name):
    f=ROOT/'plans'/(name+'.json')
    study=next(a for a in PRE['graph']['lineages'] if a['name']==name)
    check(sha(f)==study['plan_sha256'],name)
    return json.loads(f.read_text())
def clear():
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
class Memory(C.Structure):
    _fields_=[(n,C.c_ulonglong) for n in ('total','free','used')]
class Board:
    def __init__(self):
        self.lib=C.CDLL('libnvidia-ml.so.1')
        self.call(self.lib.nvmlInit_v2)
        self.h=C.c_void_p()
        self.call(self.lib.nvmlDeviceGetHandleByIndex_v2,0,C.byref(self.h))
        self.peak=0
    def call(self,fn,*args):
        rc=fn(*args)
        check(rc==0,fn.__name__+' NVML status '+str(rc))
    def sample(self):
        p=C.c_uint(); m=Memory()
        self.call(self.lib.nvmlDeviceGetPowerUsage,self.h,C.byref(p))
        self.call(self.lib.nvmlDeviceGetMemoryInfo,self.h,C.byref(m))
        self.peak=max(self.peak,m.used)
        check(p.value>0 and self.peak<7.2*2**30,'NVML guard')
        return [time.monotonic_ns(),p.value,m.used]
    def measure(self,tokens,fn):
        trace=[]; stop=threading.Event(); errors=[]
        def collect():
            try:
                while not stop.wait(.01): trace.append(self.sample())
            except BaseException as e: errors.append(e)
        torch.cuda.synchronize()
        th=threading.Thread(target=collect,daemon=True)
        th.start()
        a=self.sample()
        try:
            result=fn()
            torch.cuda.synchronize()
            b=self.sample()
        finally:
            stop.set(); th.join()
        if errors: raise errors[0]
        tr=[a]+[t for t in trace if a[0]<t[0]<b[0]]+[b]
        j=sum((v[0]-u[0])*(u[1]+v[1]) for u,v in zip(tr,tr[1:]))/2e12
        s=(b[0]-a[0])*1e-9
        return result,dict(tokens=tokens,wall_s=s,tok_s=tokens/s,latency_ms=1e3*s/tokens,nvml_avg_power_w=j/s,
            energy_j_per_tok=j/tokens,energy_tok_per_j=tokens/j,energy_wh_run=j/3600,trace_ns_mW_bytes=tr)
def start(name,fn):
    check(subprocess.run(['pgrep','-x','lake|leanchecker']).returncode==1,'Lean busy')
    pin=sha(ROOT/'PREREGISTRATION.json')
    check(pin==(ROOT/'PREREGISTRATION.sha256').read_text().split()[0],'registration')
    check(os.environ['HF_HUB_OFFLINE']=='1','offline')
    torch.cuda.set_device(0)
    torch.cuda.init()
    torch.empty(1,device='cuda:0')
    torch.cuda.reset_peak_memory_stats(0)
    torch.cuda.set_per_process_memory_fraction(.795,0)
    torch.set_num_threads(3)
    device=torch.cuda.get_device_name(0)
    check('RTX 3080' in device,device)
    board=Board()
    board.sample()
    try:
        result=fn(board)
        board.sample()
    finally:
        clear()
        board.call(board.lib.nvmlShutdown)
    live=torch.cuda.memory_allocated()
    meta=dict(prereg=pin,device=device,torch=str(torch.__version__),triton=rt.triton.__version__,peak_allocated=torch.cuda.max_memory_allocated(),
        peak_reserved=torch.cuda.max_memory_reserved(),peak_nvml=board.peak,cleanup_bytes=live,
        script=sha(Path(sys.argv[0])),common=sha(Path(__file__)),runtime=sha(Path(rt.__file__)))
    print(name,meta,flush=True)
    check(live==0 and meta['peak_reserved']<7.2*2**30,'cleanup')
    dump(R/(name+'.json'),dict(meta=meta,result=result))
def swap(m):
    # Involution. Simultaneously move each nibble and its codebook value.
    t=torch.arange(16,device='cuda',dtype=torch.uint8)
    t[2]=13; t[13]=2
    u=torch.arange(256,device='cuda',dtype=torch.long)
    table=t[u&15] | (t[u>>4]<<4)
    n=0
    for p in m.modules():
        if isinstance(p,rt.Packed):
            p.packed.copy_(table[p.packed.long()])
            p.lut.copy_(p.lut[t.long()])
            n+=1
    check(n==153,'projection count')
def packed(path):
    from transformers import AutoConfig
    cfg=AutoConfig.from_pretrained(REL,local_files_only=True)
    m=rt.load_packed(cfg,path)
    return m.eval().requires_grad_(False).cuda()
