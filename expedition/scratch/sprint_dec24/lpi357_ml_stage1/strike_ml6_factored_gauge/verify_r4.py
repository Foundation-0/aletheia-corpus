"""Independent R4 executions. Timings stay outside the deterministic result."""
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent
ENV={'CUDA_VISIBLE_DEVICES':'','HF_HUB_OFFLINE':'1'}
MODES=('-I -B','-I -O -B','-I -B -W error')
RESULT=ROOT/'results_ml6.json'
TIMING=ROOT/'timings_ml6.json'


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def check(ok,why):
    if not ok:
        raise RuntimeError(why)


def main():
    os.environ.update(ENV)
    files=[*sorted(ROOT.glob('*.py')),ROOT/'kernels_ml6.cpp',ROOT/'PROTOCOL.md']
    sources={p.name:sha(p.read_bytes()) for p in files}
    count=sum(isinstance(n,ast.Assert) for p in files if p.suffix=='.py'
              for n in ast.walk(ast.parse(p.read_bytes())))
    count+=len(re.findall(r'\bassert\s*\(',(ROOT/'kernels_ml6.cpp').read_text()))
    check(count==0,'bare assertion')
    modes=[]
    r=dict(sources=sources,env=ENV,python_version=sys.version,python=Path(sys.executable).name,
           bare_asserts=count,modes=modes,pass_all=False,json_byte_identical=True,
           stdout_byte_identical=True,wall_limit_s=120,target_s=90,rss_limit_kib=5767168)
    def save():
        (ROOT/'r4.json').write_text(json.dumps(r,indent=2,sort_keys=True,allow_nan=False)+'\n')
    start=time.perf_counter()
    for i,flags in enumerate(MODES):
        t=time.perf_counter()
        with (ROOT/'.r4-out').open('w+b') as out,(ROOT/'.r4-err').open('w+b') as err:
            proc=subprocess.Popen([sys.executable,*flags.split(),'run_strike_ml6.py'],
                                  cwd=ROOT,stdout=out,stderr=err)
            _,status,usage=os.wait4(proc.pid,0)
            wall=time.perf_counter()-t
            proc.returncode=os.waitstatus_to_exitcode(status)
            out.seek(0)
            err.seek(0)
            output,stderr=out.read(),err.read()
        (ROOT/'.r4-out').unlink()
        (ROOT/'.r4-err').unlink()
        m=dict(flags=flags,exit_code=proc.returncode,wall_s=wall,peak_rss_kib=usage.ru_maxrss,
               stderr_bytes=len(stderr),under_90_s=wall<90)
        modes.append(m)
        save()
        print(m,flush=True)
        check(not proc.returncode and not stderr,stderr.decode(errors='replace')[-2500:] or 'exit code')
        raw=RESULT.read_bytes()
        data=json.loads(raw)
        check(output and json.loads(output)['results_sha256']==sha(raw),'stdout mismatch')
        clock=json.loads(TIMING.read_bytes())
        TIMING.unlink()
        if i==0:
            baseline,first=raw,output
        r['json_byte_identical'] &= baseline==raw
        r['stdout_byte_identical'] &= first==output
        m.update(json_bytes=len(raw),json_sha256=sha(raw),stdout_bytes=len(output),
                 stdout_sha256=sha(output),timings=clock)
        save()
        check(r['json_byte_identical'] and r['stdout_byte_identical'],'byte mismatch')
        check(all(sha((ROOT/k).read_bytes())==v for k,v in sources.items()),'source changed')
    r['total_wall_s']=time.perf_counter()-start
    r['under_5_minutes']=r['total_wall_s']<300
    r['all_under_90_s']=all(m['under_90_s'] for m in modes)
    r['pass_all']=all(m['wall_s']<120 and m['peak_rss_kib']<r['rss_limit_kib'] for m in modes)
    r['measured_ok']={a:all(m['timings'][key]['ratio'][a]<=.015
                       for m in modes for key in ('mv3072','mv12288')) for a in ('B','M')}
    r['verdict']=data['summary']['verdict'].copy()
    win=any(data['summary']['arms'][a]['drift_ok'] and data['overhead']['arms'][a]['analytic_ok']
            and r['measured_ok'][a] for a in ('B','M'))
    r['verdict']['KG-ML6B']='PASS' if win else 'FALSIFIED'
    save()
    check(r['pass_all'],'R4 resource ceiling')


if __name__=='__main__':
    main()
