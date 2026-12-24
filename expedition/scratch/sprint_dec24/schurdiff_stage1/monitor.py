"""Single guarded worker. NVML polling stays independent of the PyTorch GIL."""
import ctypes as ct
import os
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory import check, save

clock = time.monotonic
u64 = ct.c_ulonglong
ptr = ct.byref


class Memory(ct.Structure):
    _fields_ = [('version', ct.c_uint)] + [(s,u64) for s in ('total','reserved','free','used')]


def ok(rc):
    check(rc == 0, f'NVML {rc}')


def run():
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1', 'guard required')
    lib = ct.CDLL('libnvidia-ml.so.1')
    dev, events = ct.c_void_p(), ct.c_void_p()
    ok(lib.nvmlInit_v2())
    ok(lib.nvmlDeviceGetHandleByIndex_v2(0, ptr(dev)))

    def get(name, *args, kind=ct.c_uint):
        x = kind()
        if kind is Memory:
            x.version = ct.sizeof(x) | (2 << 24)
        ok(getattr(lib, 'nvmlDeviceGet'+name)(dev, *args, ptr(x)))
        return x.used if kind is Memory else x.value

    watch = get('SupportedEventTypes',kind=u64) & 11
    check(watch & 8, 'Xid unavailable')
    ok(lib.nvmlEventSetCreate(ptr(events)))
    ok(lib.nvmlDeviceRegisterEvents(dev, u64(watch), events))
    tick = start = clock()
    proc = None
    meta = dict(watch=watch, samples=[], faults=[], rc=None)
    flag = Path('PAUSE')
    flag.unlink(missing_ok=True)
    try:
        while True:
            data = (u64*16)()
            rc = lib.nvmlEventSetWait_v2(events,ptr(data),0)
            temp = get('Temperature',0)
            mem = get('MemoryInfo_v2',kind=Memory)
            bits = get('CurrentClocksThrottleReasons',kind=u64)
            t = clock()-start
            meta['samples'].append([t,temp,mem,bits,rc])
            check(rc == 10, f'NVML event or error {rc} {list(data)[:3]}')
            check(0 < temp and mem <= 7680*2**20 and not bits & 0xc8, 'sensor trip')
            check(t < 840, '840s hard stop')
            if proc is None:
                check(temp <= 60, f'start {temp}C')
                print('GPU start',temp,'watch',watch,flush=True)
                proc = subprocess.Popen([sys.executable,'-I','-B','gpu.py'])
            if temp >= 78 and not flag.exists():
                flag.touch()
            if temp <= 75 and flag.exists():
                flag.unlink()
            if proc.poll() is not None:
                meta.update(rc=proc.returncode, seconds=clock()-start)
                break
            tick += .05
            time.sleep(max(0,min(tick,start+839.96)-clock()))
    except BaseException as exc:
        meta['faults'].append(repr(exc))
        raise
    finally:
        if proc is not None and proc.poll() is None:
            proc.kill()
            proc.wait()
        ok(lib.nvmlEventSetFree(events))
        ok(lib.nvmlShutdown())
        post = subprocess.check_output(['nvidia-smi','-i','0','--query-gpu=memory.used,temperature.gpu',
                                       '--format=csv,noheader,nounits'], text=True)
        meta['post_mib'],meta['post_temp'] = map(int,post.strip().split(','))
        meta['total_seconds'] = clock()-start
        save('telemetry.json',meta)
        print('post-exit MiB,C',post.strip(),'elapsed',meta['total_seconds'],flush=True)
    check(meta['rc']==0 and meta['post_mib'] < 50 and meta['total_seconds'] <= 840,'exit')


if __name__ == '__main__':
    run()
