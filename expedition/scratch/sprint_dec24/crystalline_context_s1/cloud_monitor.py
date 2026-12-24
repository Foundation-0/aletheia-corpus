"""Monitor in a separate, CUDA-free process. Use local mmap for every live timing read."""
import ctypes as ct
import hashlib
import json
import mmap
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns as now, sleep

sys.path.insert(0,str(Path(__file__).resolve().parent))
from cloud_record import FILES, OUT, MANIFEST, sha, save, summarize, report
from gates import require
from sensors import Controller, Sensors, Memory, Util, HARD, RESUME, PERIOD, HW_FAULT, interlock



class CloudSensors(Sensors):
    def __init__(self):
        self.lib=ct.CDLL('libnvidia-ml.so.1')
        self.dev=ct.c_void_p()
        self.check(self.lib.nvmlInit_v2())
        self.check(self.lib.nvmlDeviceGetHandleByIndex_v2(0,ct.byref(self.dev)))
        self.watch=self.get('SupportedEventTypes',dtype=ct.c_ulonglong)&0xb
        require(self.watch&8 and HW_FAULT==0xc8,'Xid/thermal interlock unavailable')
        self.events=ct.c_void_p()
        self.check(self.lib.nvmlEventSetCreate(ct.byref(self.events)))
        self.check(self.lib.nvmlDeviceRegisterEvents(self.dev,ct.c_ulonglong(self.watch),self.events))

    def sample(self):
        util=Util()
        s=dict(ns=now(),gpu_c=self.get('Temperature',0),
               throttle=self.get('CurrentClocksThrottleReasons',dtype=ct.c_ulonglong))
        self.check(self.lib.nvmlDeviceGetUtilizationRates(self.dev,ct.byref(util)))
        s.update(vram_mib=self.get('MemoryInfo_v2',dtype=Memory)/2**20,util=util.gpu,events=0)
        event=(ct.c_ulonglong*16)()
        rc=self.lib.nvmlEventSetWait_v2(self.events,ct.byref(event),0)
        if rc!=10:
            self.check(rc)
            raise RuntimeError(f'NVML event {event[1]:#x} data {event[2]}')
        interlock(s)
        s.update(power_ns=now(),power_w=self.get('PowerUsage')/1000,
                 sm_mhz=self.get('ClockInfo',1),mem_mhz=self.get('ClockInfo',2))
        return s


def monitor(d):
    require(d['files']['manifest_b.json']==MANIFEST and d['host_kib']>=12*2**20,'manifest/host')
    sensor=CloudSensors()
    d['watch']=sensor.watch
    ctrl=Controller()
    flag=Path('PAUSE')
    with Path('live.bin').open('w+b') as file:
        file.truncate(8)
        live=mmap.mmap(file.fileno(),8)
    proc=last=None
    generation=0
    tick=start=now()
    try:
        while True:
            s=sensor.sample()
            s['action'],s['state']=ctrl.update(s)
            d['samples'].append(s)
            if s['gpu_c']>=HARD:
                flag.touch()
            elif s['gpu_c']<=RESUME:
                flag.unlink(missing_ok=True)
            s['paused']=flag.exists()
            key=(s['action'],s['paused'])
            generation+=int(key!=last)
            last=key
            live[:]=((generation<<32)|len(d['samples'])).to_bytes(8,'little')
            require(s['ns']-start<1800*10**9,'timeout')
            if proc is None:
                require(s['gpu_c']<=60 and s['vram_mib']<50 and s['util']==0,'preflight '+str(s))
                print('NVML start',s['gpu_c'],'C',s['vram_mib'],'MiB watch',sensor.watch,flush=True)
                proc=subprocess.Popen([sys.executable,'-I','-B','-u','cloud_worker.py'],
                                      env=dict(os.environ,CLOUD_NVML_ACTIVE='1'))
            if d["rc"] is not None:
                break
            if proc.poll() is not None:
                d["rc"]=proc.returncode
            tick+=PERIOD
            sleep(max(0,(tick-now())/1e9))
    finally:
        if proc and proc.poll() is None:
            proc.kill()
            d['rc']=proc.wait()
        live.close()
        sensor.check(sensor.lib.nvmlEventSetFree(sensor.events))
        sensor.check(sensor.lib.nvmlShutdown())
    require(d['rc']==0 and s['vram_mib']<50 and s['gpu_c']<HARD,'worker exit/postflight')


def main():
    start=now()
    d=dict(schema='LPI328B.cloud.1',files={p:sha(p) for p in FILES},samples=[],faults=[],
           host_kib=int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0]),
           rc=None,watch=0,track_a_p=['1','1'],track_c_p=['1','1'])
    try:
        monitor(d)
    except BaseException as exc:
        d['faults'].append(repr(exc))
        print('Monitor stopped',repr(exc))
    if d['samples']:
        d['post_mib']=d['samples'][-1]['vram_mib']
        d['post_c']=d['samples'][-1]['gpu_c']
    d['elapsed_s']=(now()-start)/1e9
    if Path('worker.json').exists():
        d['run']=json.loads(Path('worker.json').read_bytes())
    results=summarize(d)
    path=OUT/'replay_crystalline_s1.json'
    raw=(json.dumps(d,allow_nan=False,separators=(',',':'))+'\n').encode()
    path.write_bytes(raw)
    digest=hashlib.sha256(raw).hexdigest()
    path.with_suffix('.sha256').write_text(digest+'  '+path.name+'\n')
    save(OUT/'results.json',results)
    (OUT/'CRYSTALLINE_STAGE1_REPORT.md').write_text(report(results))
    print(json.dumps(dict(verdict=results['verdict'],stage=results['stage'],sha256=digest,
                          peak_mib=results['nvml_peak_mib'],faults=d['faults'])),flush=True)
    return int(results['verdict']=='ERROR')


if __name__=='__main__':
    sys.exit(main())
