import ctypes as c
import json, sys, time, pathlib, subprocess, statistics
root=pathlib.Path(__file__).resolve().parent
n=c.CDLL('libnvidia-ml.so.1')
h=c.c_void_p()
def ck(code):
    if code: raise RuntimeError(code)
ck(n.nvmlInit_v2())
ck(n.nvmlDeviceGetHandleByIndex_v2(0,c.byref(h)))
name=c.create_string_buffer(128)
ck(n.nvmlDeviceGetName(h,name,128))
if b"3080 Laptop" not in name.value: raise SystemExit(name.value)
class Memory(c.Structure):
    _fields_=[('version',c.c_uint)]+[(k,c.c_ulonglong) for k in ('total','reserved','free','used')]
def mem():
    m=Memory(c.sizeof(Memory)|(2<<24))
    ck(n.nvmlDeviceGetMemoryInfo_v2(h,c.byref(m)))
    return m.used
def get(key,typ):
    v=typ()
    ck(getattr(n,'nvmlDeviceGet'+key)(h,c.byref(v)))
    return v.value
def energy():
    return get('TotalEnergyConsumption',c.c_ulonglong)
def power():
    return get('PowerUsage',c.c_uint)
def measure():
    idle=mem()
    print(name.value, idle/2**20, 'MiB before',flush=True)
    data=[]
    with open(root/'samples.jsonl','w') as stream:
        a=energy()
        start=time.monotonic_ns()
        p=subprocess.Popen([sys.executable,'-I','-B','verify.py','--library',str(root/'scan.so')],stdout=stream)
        try:
            while p.poll() is None:
                data.append((time.monotonic_ns()-start,power(),mem()))
                time.sleep(.01)
        finally:
            if p.poll() is None: p.kill();p.wait()
        end=time.monotonic_ns()
        b=energy()
    for i in range(100):
        released=mem()
        if released < 50*2**20: break
        time.sleep(.1)
    report=dict(name=name.value.decode(),WEIGHTS=0,exit=p.returncode,idle_bytes=idle,
        start_mJ=a,end_mJ=b,energy_J=(b-a)/1000,elapsed_ns=end-start,
        average_W=(b-a)*1e6/(end-start),sample_mean_W=statistics.mean(row[1] for row in data)/1000,
        peak_bytes=max(row[2] for row in data),released_bytes=released,samples=len(data))
    print(report)
    (root/'telemetry.json').write_text(json.dumps(report,indent=2)+'\n')
    (root/'power.csv').write_text('elapsed_ns,power_mW,used_bytes\n'+''.join('%d,%d,%d\n'%row for row in data))
    if released >= 50*2**20 or p.returncode or b<=a: raise SystemExit(1)
try: measure()
finally: ck(n.nvmlShutdown())
