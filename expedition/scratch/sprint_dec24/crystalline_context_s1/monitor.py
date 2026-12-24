"""Independent 20 Hz monitor, one CUDA worker, cumulative dispatch deadline."""
import ctypes
import hashlib
import json
import os
import mmap
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from sensors import Sensors, Controller, HARD, RESUME, PERIOD
from gates import prior, require

def save(path,data):
    tmp = path.with_suffix('.new')
    tmp.write_text(json.dumps(data,allow_nan=False,separators=(',',':'))+'\n')
    tmp.replace(path)


def run():
    require(os.environ['ALETHEIA_RESOURCE_GUARD_ACTIVE']=='1' and os.environ['CUDA_VISIBLE_DEVICES']=='0'
            and os.environ['HF_HUB_OFFLINE']=='1','guard')
    start = time.perf_counter_ns()
    mem = int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
    require(mem>=12*2**20,'host memory')
    data = dict(schema='LPI328B.1',track_a=prior(),host_kib=mem,freeze=Path('freeze.sha256').read_text(),
                samples=[],faults=[],rc=None,offline=True,cloud_usd=0)
    sensor,ctrl = Sensors(),Controller()
    require(sensor.watch&8,'Xid unavailable')
    data['watch']=sensor.watch
    flag=Path('PAUSE')
    flag.unlink(missing_ok=True)
    with Path('live.bin').open('w+b') as file:
        file.truncate(8)
        live=mmap.mmap(file.fileno(),8)
    generation=0
    last=None
    proc=None
    tick=time.perf_counter_ns()
    try:
        while True:
            s=sensor.sample()
            s['action'],s['state']=ctrl.update(s)
            data['samples'].append(s)
            if s['gpu_c']>=HARD:
                flag.touch()
            elif s['gpu_c']<=RESUME:
                flag.unlink(missing_ok=True)
            s['paused']=flag.exists()
            key=(s['action'],s['paused'])
            generation+=int(key!=last)
            last=key
            live[:]=((generation<<32)|len(data['samples'])).to_bytes(8,'little')
            require((s['ns']-start)<2695*10**9,'timeout')
            if proc is None:
                require(0<s['gpu_c']<=60 and s['vram_mib']<50,'GPU preflight')
                print('start',s['gpu_c'],'C',s['vram_mib'],'MiB',mem/2**20,'GiB available',flush=True)
                proc=subprocess.Popen([sys.executable,'-I','-B','-u','worker.py'])
            if proc.poll() is not None:
                data['rc']=proc.returncode
                break
            tick+=PERIOD
            time.sleep(max(0,(tick-time.perf_counter_ns())/1e9))
    except BaseException as exc:
        data['faults'].append(repr(exc))
        raise
    finally:
        if proc and proc.poll() is None:
            proc.kill()
            proc.wait()
        live.close()
        sensor.check(sensor.lib.nvmlEventSetFree(sensor.events))
        sensor.check(sensor.lib.nvmlShutdown())
        post=subprocess.check_output(['nvidia-smi','-i','0','--query-gpu=memory.used,temperature.gpu',
                                      '--format=csv,noheader,nounits'],text=True)
        data['post_mib'],data['post_c']=map(int,post.split(','))
        data['elapsed_s']=(time.perf_counter_ns()-start)/1e9
        if Path('worker.json').exists():
            data['run']=json.loads(Path('worker.json').read_bytes())
        path=Path('replay_crystalline_s1.json')
        save(path,data)
        path.with_suffix('.sha256').write_text(hashlib.sha256(path.read_bytes()).hexdigest()+'  '+path.name+'\n')
        print('exit',post.strip(),data['rc'],data['elapsed_s'],flush=True)
    require(data['rc']==0 and data['post_mib']<50 and data['run']['allocated_exit']==0,'cleanup')


if __name__=='__main__':
    run()
