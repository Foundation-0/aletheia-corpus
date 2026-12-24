"""Common record and report for the single cloud run. Standard library only."""
import hashlib
import json
from pathlib import Path
from statistics import fmean
from gates import ARMS

OUT=Path('/mnt/lpi328b_s1/out')
PRIOR=[[0,0,0],[0,0,0]]  # Explicit unit p slots for A, no invented trials
FILES=('PROTOCOL.md','manifest_b.json','manifest_b.sha256','cloud_run_b.sh',
       'cloud_record.py','cloud_monitor.py','cloud_worker.py','cloud_math.py',
       'cloud_decode.py','cloud_sparse.py','sensors.py','partition_and_nulls.py','packed.py','gates.py')
# The manifest records the final Xet cache target. The LFS ID is the byte SHA-256.
XET='8bff19ad30d83352b41b698b3a39904f966f62029771306387e57cb4b2664073'
WEIGHT_SHA='a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796'
MANIFEST='afad53febf8ec0b6d1fc817f1fc36052d1bf88e25444041368e2c7e0bc191fd4'


def sha(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda:stream.read(2**20),b''):
            h.update(chunk)
    return h.hexdigest()


def save(path,data):
    path.write_text(json.dumps(data,allow_nan=False,separators=(',',':'))+'\n')


def summarize(d):
    run=d.get('run',{})
    stage=run.get('stage','startup')
    ok=d['rc']==0 and not d['faults'] and run.get('allocated_exit')==0
    verdict='ERROR'
    if ok and stage in ('GPU_PASS','KILL_QUALITY','KILL_FIDELITY','KILL_TIMING'):
        verdict='STAGE1_PASS' if stage=='GPU_PASS' else 'STAGE1_FAIL'
    nll={k:[fmean(v[:600]),fmean(v[600:])] for k,v in run.get('nll',{}).items()}
    return dict(verdict=verdict,stage=stage,nll=nll,quality=run.get('quality'),kl=run.get('kl'),
                speed={b:v['speed'] for b,v in (run.get('timing') or {}).items()},
                peak_bytes=run.get('peak'),allocated_exit=run.get('allocated_exit'),
                nvml_peak_mib=max((s['vram_mib'] for s in d['samples']),default=None),
                samples=len(d['samples']),faults=d['faults'],post_mib=d.get('post_mib'))


def report(r):
    lines=['# LPI-328b · Crystalline Context · '+r['verdict'], '',
           'L40S · seed 328 · '+r['stage'], '',
           '| Arm | C4 mean NLL | WT2 mean NLL | C4 PPL | WT2 PPL |',
           '|---|---:|---:|---:|---:|']
    q=r['quality']
    if q:
        for k,v in r['nll'].items():
            lines.append(f"| {k} | {v[0]:.10f} | {v[1]:.10f} | {q['ppl'][k][0]:.8f} | {q['ppl'][k][1]:.8f} |")
        lines.extend(['','600 distinct C4 hosts, four WT2 windows. Exact one-sided sign tests exclude ties. A and C each occupy two unit p slots.'])
        for i,k in enumerate(ARMS[1:]):
            lines.extend(['',f"**B vs {k}** · W/L/T {'/'.join(map(str,q['counts'][i]))} · PPL gain {q['gains'][i]:.6%}",
                          f"- Raw p = `{q['raw'][2+i]}`",f"- Holm-6 p = `{q['adjusted'][2+i]}`"])
        lines+=['',f"Full W4 PPL ratio {q['ratio']:.8f}",'']
        lines += [f"- {k} {'PASS' if v else 'FAIL'}" for k,v in q['checks'].items()]
    lines+=['','## Fidelity and full decode','']
    if r['kl']:
        for b,v in r['kl'].items():
            lines.append(f"- B={b} free KL {v['free']:.10g}, frozen-mask KL {v['frozen']:.10g}")
    else:
        lines.append('Free and frozen-mask KL were not reached.')
    if r['speed']:
        for b,v in r['speed'].items():
            lines.append(f"- B={b} speedup {v:.6f}× vs "+('Normal' if int(b)<=2 else 'Full W4'))
    else:
        lines.append('Decode timing was not reached.')
    lines+=['',f"NVML samples {r['samples']}, faults/Xids {r['faults']}, peak {r['nvml_peak_mib']} MiB, post {r['post_mib']} MiB.",
            f"PyTorch peak {r['peak_bytes']} bytes, allocated at exit {r['allocated_exit']} bytes."]
    return '\n'.join(lines)+'\n'
