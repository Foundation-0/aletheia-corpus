import sys,ctypes as c,subprocess,time,os,runpy,gc
def check(rc):
    if rc: raise RuntimeError(rc)
def monitor():
    n=c.CDLL('libnvidia-ml.so.1')
    h=c.c_void_p()
    check(n.nvmlInit_v2())
    check(n.nvmlDeviceGetHandleByIndex_v2(0,c.byref(h)))
    m=(c.c_ulonglong*5)()
    m[0]=c.sizeof(m)+(2<<24)
    w=c.c_uint()
    def read():
        check(n.nvmlDeviceGetMemoryInfo_v2(h,c.byref(m)))
        return m[4]/2**20
    def watts():
        check(n.nvmlDeviceGetPowerUsage(h,c.byref(w)))
        return w.value*.001
    start=t=time.monotonic()
    peak=read()
    e=0
    proc=subprocess.Popen([sys.executable,'-I','-B','monitor.py','inside',*sys.argv[1:]])
    while proc.poll() is None:
        peak=max(peak,read())
        if peak>=5100:
            proc.kill()
        now=time.monotonic()
        e+=watts()*(now-t)
        t=now
        time.sleep(.02)
    for i in range(40):
        if read()<50: break
        time.sleep(.25)
    print('run',sys.argv[1:],'peak_MiB',peak,'exit_MiB',read(),'s',t-start,'nvml_avg_power_w',e/(t-start),'energy_j',e,flush=True)
    if peak>=5120 or read()>=50: raise RuntimeError('memory')
    sys.exit(proc.returncode)
if sys.argv[1]!='inside': monitor()
sys.argv=sys.argv[2:]
try:
    if sys.argv[0].endswith('.py'): runpy.run_path(sys.argv[0],run_name='__main__')
    else: subprocess.run(sys.argv,check=True)
finally:
    import torch
    gc.collect()
    torch.cuda.empty_cache()
    print('allocated',torch.cuda.memory_allocated(),'peak_reserved',torch.cuda.max_memory_reserved(),flush=True)
    if torch.cuda.memory_allocated()!=0: raise RuntimeError('leak')
