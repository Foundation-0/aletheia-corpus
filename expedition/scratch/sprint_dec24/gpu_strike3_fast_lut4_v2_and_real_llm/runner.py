"""Guarded device runner. NVML via driver CLI, energy by midpoint integration."""
import csv
import ctypes as c
import gc
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import traceback
from time import perf_counter as now

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT/"src"))
import torch


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def save(path, rows):
    with open(path, 'w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


class Meter:
    def __init__(self):
        self.samples = []
        self.log=open("logs/"+sys.argv[1]+".raw","w",buffering=1)
        self.proc = subprocess.Popen(['nvidia-smi', '-i', '0',
            '--query-gpu=power.draw,memory.used', '--format=csv,noheader,nounits',
            '-lms', '10'], stdout=subprocess.PIPE, text=True)
        self.reader = threading.Thread(target=self.poll, daemon=True)
        self.reader.start()

    def poll(self):
        for line in self.proc.stdout:
            w, m = line.split(',')
            self.samples.append((now(), float(w), int(m)))
            print(*self.samples[-1],file=self.log)
            if int(m) >= (1420 if sys.argv[1]=="audit" else 5340):
                os.kill(os.getpid(), signal.SIGINT)
                return

    def close(self):
        self.proc.terminate()
        self.proc.wait(timeout=5)
        self.reader.join()
        self.proc.stdout.close()
        self.log.close()

    def window(self, start, end, units):
        rows = [r for r in self.samples if start <= r[0] <= end]
        check(len(rows) >= 2 and units > 0, 'missing telemetry')
        edges = [start] + [(a[0]+b[0])/2 for a,b in zip(rows,rows[1:])] + [end]
        j = sum(w*(b-a) for (_,w,_),a,b in zip(rows,edges,edges[1:]))
        return dict(start=start, end=end, seconds=end-start, samples=len(rows),
                    units=units, nvml_avg_power_w=j/(end-start), energy_wh_run=j/3600,
                    energy_j_per_tok=j/units, energy_tok_per_j=units/j,
                    energy_mj_per_vec=1000*j/units, board_peak_mib=max(r[2] for r in rows))


def main(stage):
    import faulthandler
    faulthandler.dump_traceback_later(90,repeat=True)
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    check(os.getenv('HF_HUB_OFFLINE')=='1','cache only')
    meter=Meter()
    start=now()
    units=0
    try:
        torch.cuda.set_device(0)
        torch.cuda.init()
        torch.cuda.set_per_process_memory_fraction(.105 if stage=='audit' else .56,0)
        torch.cuda.reset_peak_memory_stats(0)
        props=torch.cuda.get_device_properties(0)
        print(props,torch.__version__)
        check((props.major,props.minor)==(8,6) and '3080 Laptop' in props.name,'device')
        torch.set_float32_matmul_precision('highest')
        torch.manual_seed(7654)
        module=__import__('sweep' if stage.startswith('grid') else stage if stage in ('sweep','audit','states') else 'decoder')
        with torch.no_grad():
            units=module.run(meter,stage)
        torch.cuda.synchronize()
        faulthandler.cancel_dump_traceback_later()
    except BaseException as exc:
        traceback.print_exception(exc)
        traceback.clear_frames(exc.__traceback__)
        exc.__traceback__=None
        raise
    finally:
        gc.collect()
        torch.cuda.empty_cache()
        end=now()
        meter.close()
        info=dict(final_allocated_bytes=torch.cuda.memory_allocated(),peak_allocated_bytes=torch.cuda.max_memory_allocated(),
                  stage=stage,completed=bool(units))
        if meter.samples:
            save('logs/'+stage+'_power.csv',[dict(time=t,power_w=w,mib=m) for t,w,m in meter.samples])
            info.update(meter.window(start,end,units or 1))
            if not units:
                info['units']=0
                for key in ('energy_j_per_tok','energy_tok_per_j','energy_mj_per_vec'):
                    info[key]=None
        print(info)
        Path('results',stage+'.stage.json').write_text(json.dumps(info,allow_nan=False,indent=2)+'\n')
        check(info['final_allocated_bytes']==0 and info['board_peak_mib']<=(1536 if stage=='audit' else 5632),'device teardown')
main(sys.argv[1])
