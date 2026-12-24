import os, ctypes as ct, json, time
from pathlib import Path

def check(x):
    if x!=0:
        raise RuntimeError(f'NVML status {x}')

class Device:
    def __init__(self):
        if os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE')!='1':
            raise RuntimeError('run via guarded.sh')
        self.lib=ct.CDLL('libnvidia-ml.so.1')
        self.handle=ct.c_void_p()
        check(self.lib.nvmlInit_v2())
        check(self.lib.nvmlDeviceGetHandleByIndex_v2(0,ct.byref(self.handle)))
        name=ct.create_string_buffer(128)
        check(self.lib.nvmlDeviceGetName(self.handle,name,128))
        self.name=name.value.decode()

    def sample(self):
        mem=(ct.c_ulonglong*3)()
        mw=ct.c_uint()
        check(self.lib.nvmlDeviceGetMemoryInfo(self.handle,ct.byref(mem)))
        check(self.lib.nvmlDeviceGetPowerUsage(self.handle,ct.byref(mw)))
        return time.perf_counter_ns(),mw.value,mem[2]

if __name__=='__main__':
    d=Device()
    import subprocess
    def query(field):
        return int(subprocess.check_output(["nvidia-smi","-i","0","--query-gpu="+field,"--format=csv,noheader,nounits"]))
    actual=query("memory.used")
    reserved=query("memory.reserved")
    _,mw,used=d.sample()
    record=dict(name=d.name,mib=actual,reserved_mib=reserved,nvml_v1_mib=used/2**20,mw=mw,unix=time.time(),freed=actual<50)
    print(record,flush=True)
    Path('idle.json').write_text(json.dumps(record,indent=2)+'\n')
    if not record['freed']: raise RuntimeError('GPU not freed')
