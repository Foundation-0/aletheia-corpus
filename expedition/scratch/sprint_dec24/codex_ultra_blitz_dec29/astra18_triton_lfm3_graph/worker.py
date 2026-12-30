"""Guarded entry. Board observations cover the entire experiment, not just timed work."""
import sys, os, gc, traceback, signal, threading, resource, time, ctypes as ct
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from protocol import ROOT, ENV, plan, sha, need, write, A16
os.chdir(ROOT)
need(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and os.getenv('ALETHEIA_RESOURCE_GUARD_LOCK'),'use guard.sh')
need(sys.flags.isolated and sys.dont_write_bytecode and all(os.getenv(k)==v for k,v in ENV.items()),'env')
import torch, triton

class Memory(ct.Structure):
    _fields_=[(name,ct.c_ulonglong) for name in ('total','free','used')]

class Board:
    def __init__(self,limit):
        self.lib=ct.CDLL("libnvidia-ml.so.1")
        self.handle=ct.c_void_p()
        self.stop=threading.Event()
        self.thread=threading.Thread(target=self.track,daemon=True)
        self.meters={}
        self.trace=[]
        self.errors=[]
        self.active=False
        self.limit=limit
    def start(self):
        self.call("nvmlInit_v2")
        self.active=True
        self.call("nvmlDeviceGetHandleByIndex_v2",0,ct.byref(self.handle))
        self.trace.append(self.sample())
        self.thread.start()
    def call(self,name,*args):
        need(getattr(self.lib,name)(*args)==0,name)
    def sample(self):
        p=ct.c_uint()
        mem=Memory()
        self.call("nvmlDeviceGetPowerUsage",self.handle,ct.byref(p))
        need(p.value>0,"power")
        self.call("nvmlDeviceGetMemoryInfo",self.handle,ct.byref(mem))
        need(0<mem.used<self.limit,"NVML limit")
        return [time.monotonic_ns(),p.value,mem.used]
    def track(self):
        try:
            while not self.stop.is_set():
                self.trace.append(self.sample())
                self.stop.wait(.008)
        except BaseException as e: self.errors.append(str(e))
    def measure(self,key,units,fn,repeat=False):
        need(key not in self.meters and not self.errors,key)
        torch.cuda.synchronize()
        start=self.sample()
        i=len(self.trace)
        reps=0
        while True:
            result=fn()
            torch.cuda.synchronize()
            reps+=1
            if not repeat or (time.monotonic_ns()-start[0]>=320000000 and len(self.trace)-i>=24): break
        end=self.sample()
        t=[start]+[v for v in self.trace[i-1:] if start[0]<v[0]<end[0]]+[end]
        s=(end[0]-start[0])/1e9
        j=sum((b[0]-a[0])*(a[1]+b[1]) for a,b in zip(t,t[1:]))/2e12
        need(len(t)>=20 and s>=.25 and j>0 and not self.errors,(key,s,len(t)))
        self.meters[key]=dict(start=start,end=end,samples=len(t),reps=reps,units=units*reps,s=s,j=j)
        return result
    def close(self):
        self.stop.set()
        if self.thread.ident is not None: self.thread.join()
        if self.active: self.call("nvmlShutdown")
        need(not self.errors and self.trace,self.errors)

def release(exc):
    seen=set()
    while exc is not None and id(exc) not in seen:
        seen.add(id(exc))
        traceback.clear_frames(exc.__traceback__)
        exc.__traceback__=None
        exc=exc.__context__ or exc.__cause__
def terminate(*args): raise InterruptedError("guard termination")
def main():
    attempt=sys.argv[1]
    name=attempt.split('.')[0]
    p,h=plan()
    need(sha(A16/'windows.json')==p['windows'],'window pin')
    files=['worker.py','guard.sh']+{'NUM':['triton_dilated_solve.py','numeric.py'],'E1':['triton_dilated_solve.py','training.py','e1.py'],'E2':['training.py','e2.py'],'E3':['router.py','fixtures.py','live.py']}[name]
    meta=dict(attempt=attempt,seal=h,begin=time.time_ns(),env=ENV,code={f:sha(f) for f in files},torch=str(torch.__version__),triton=triton.__version__,guard=True,state='STARTED')
    logfile=attempt+'.run.json'
    write(logfile,meta)
    signal.signal(signal.SIGTERM,terminate)
    limit=int((5 if name=='E3' else 6.5)*2**30)
    board=out=None
    try:
        torch.set_num_threads(2)
        torch.use_deterministic_algorithms(name!='E3')
        torch.backends.cuda.matmul.allow_tf32=False
        torch.backends.cudnn.allow_tf32=False
        torch.cuda.set_device(0)
        torch.empty(1,device="cuda")
        torch.cuda.set_per_process_memory_fraction(.532 if name=='E3' else .72)
        torch.cuda.reset_peak_memory_stats()
        meta.update(device=torch.cuda.get_device_name(),tf32=torch.backends.cuda.matmul.allow_tf32 or torch.backends.cudnn.allow_tf32)
        need(meta['device']=='NVIDIA GeForce RTX 3080 Laptop GPU' and not meta['tf32'],'GPU')
        board=Board(limit)
        board.start()
        module=__import__(dict(NUM='numeric',E1='e1',E2='e2',E3='live')[name])
        out=module.study(board,p)
        torch.cuda.synchronize()
        write(name+'.json',out)
        meta.update(state='RECORDED',result=sha(name+'.json'))
    except BaseException as exc:
        meta.update(state='ERROR',error=''.join(traceback.format_exception(exc)))
        print(meta['error'])
        release(exc)
    finally:
        out=None
        try:
            if board:
                board.close()
                write(attempt+'.power.json',dict(meters=board.meters,trace=board.trace))
                meta.update(peak_nvml=max(row[2] for row in board.trace),power=sha(attempt+'.power.json'),intervals=len(board.meters))
        finally:
            board=None
            if torch.cuda.is_initialized():
                meta.update(allocated=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved())
                gc.collect()
                torch.cuda.synchronize()
                torch.cuda.empty_cache()
                meta.update(cleanup_bytes=torch.cuda.memory_allocated())
            meta.update(end=time.time_ns(),peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024)
            write(logfile,meta,True)
            print({k:v for k,v in meta.items() if k not in ['code','env','error']})
            need(meta.get('cleanup_bytes')==0 and max(meta['reserved'],meta.get('peak_nvml',0))<limit and meta['peak_rss']<4*2**30,'resources')
    need(meta['state']=='RECORDED','run failed')
if __name__=='__main__': main()
