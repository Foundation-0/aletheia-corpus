"""Execute independent offline modes and compare the actual byte streams."""
import ast
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PY = '[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3'
SRC = ROOT/'run_strike_ml5b.py'
ENV = {'CUDA_VISIBLE_DEVICES':'','HF_HUB_OFFLINE':'1'}
MODES = ('-I -B','-I -O -B','-I -B -W error')
RESULT = ROOT/'results_ml5b.json'
TIMINGS = ROOT/'timings_ml5b.json'


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def require(valid,reason):
    if not valid:
        raise RuntimeError(reason)


def costs(data,clocks):
    d = data['dory']
    check = d['checkpoint']
    fitted = d['fit_elements']
    scored = d['clean']['I']['count']
    total = check['mixer_parameters']
    readout = 2*check['config']['vocab_size']*check['config']['hidden_size']
    def mean(k):
        return statistics.mean(m[k] for m in clocks['seeds'].values())
    initial = mean('kh_s')/scored
    apply = mean('held_rotate_s')/(scored-fitted)
    quant = clocks['quant_panels_s']/scored
    heads = mean('v_s')*check['layer_counts']['full_attention']
    once = mean('qc_s')+initial*fitted+apply*(total-fitted+readout)+heads+quant*total
    full = (mean('qc_s')/fitted+initial+quant)*total+apply*readout+heads
    return dict(estimated_fit_first_of_each_then_transfer_s=once,
                estimated_joint_52_layer_fit_s=full,projected_mixer_elements=total,
                projected_embedding_and_head_elements=readout,
                caveat='Hypothetical CPU arithmetic only. The dense loop gauge is obstructed. '
                       'Linear scaling of measured KH, QC (including fixed solve), transfer, six V fits, '
                       'and combined BF16/W3/W4 panels. Excludes I/O, folding, packing, conditioned adapters '
                       'and loop repairs. No throughput or PPL measurement.')


def verify():
    require(sys.executable==PY and all(os.getenv(k)==v for k,v in ENV.items()),'offline environment')
    sources = {p:sha((ROOT/p).read_bytes()) for p in (SRC.name,'kernels.cpp','PROTOCOL.md','verify_r4.py')}
    count = sum(isinstance(n,ast.Assert) for p in (SRC,Path(__file__))
                for n in ast.walk(ast.parse(p.read_bytes())))
    require(count==0,'bare asserts')
    r4 = dict(env=ENV,python=PY,python_version=sys.version,sources_sha256=sources,bare_asserts=count,
              wall_limit_s=180,wall_target_s=150,rss_limit_kib=6*1024**2,modes=[],
              json_byte_identical=True,stdout_byte_identical=True,pass_all=False)
    def record():
        (ROOT/'r4.json').write_text(json.dumps(r4,indent=2,sort_keys=True,allow_nan=False)+'\n')
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        for i,flags in enumerate(MODES):
            out,err = Path(tmp)/'out',Path(tmp)/'err'
            with out.open('wb') as stdout,err.open('wb') as stderr:
                t = time.perf_counter_ns()
                proc = subprocess.Popen([PY,*flags.split(),str(SRC)],cwd=ROOT,stdout=stdout,stderr=stderr)
                _,status,usage = os.wait4(proc.pid,0)
                proc.returncode = os.waitstatus_to_exitcode(status)
                wall = (time.perf_counter_ns()-t)/1e9
            report = dict(flags=flags,wall_s=wall,peak_rss_kib=usage.ru_maxrss,
                          stderr_bytes=err.stat().st_size,exit_code=proc.returncode,under_150_s=wall<150)
            r4['modes'].append(report)
            print(i+1,report,flush=True)
            if proc.returncode or report['stderr_bytes']:
                record()
                raise RuntimeError(err.read_text()[-2500:] or 'mode failed')
            result,output = RESULT.read_bytes(),out.read_bytes()
            clocks = json.loads(TIMINGS.read_bytes())
            TIMINGS.unlink()
            data = json.loads(result)
            require(output and json.loads(output)['results_sha256']==sha(result),'result/stdout mismatch')
            if i==0:
                first,first_out = result,output
            r4['json_byte_identical'] &= first==result
            r4['stdout_byte_identical'] &= first_out==output
            report.update(json_bytes=len(result),stdout_bytes=len(output),json_sha256=sha(result),
                          stdout_sha256=sha(output),timings=clocks,conversion=costs(data,clocks))
            record()
            require(all(sha((ROOT/p).read_bytes())==v for p,v in sources.items()),'changed source')
            require(r4['json_byte_identical'] and r4['stdout_byte_identical'],'byte mismatch')
    r4['target_150_met'] = all(m['under_150_s'] for m in r4['modes'])
    r4['pass_all'] = all(m['wall_s']<180 and m['peak_rss_kib']<r4['rss_limit_kib'] for m in r4['modes'])
    record()
    require(r4['pass_all'],'R4 resource ceiling')


if __name__=='__main__':
    verify()
