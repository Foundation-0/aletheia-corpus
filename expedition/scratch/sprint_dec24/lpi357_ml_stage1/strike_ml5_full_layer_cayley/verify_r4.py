"""Run each mode from scratch. Wall and conversion clocks stay out of deterministic output."""
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PY = '[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3'
SRC = ROOT / 'run_strike_ml5.py'
ENV = {'CUDA_VISIBLE_DEVICES': '', 'HF_HUB_OFFLINE': '1'}
MODES = ('-I -B', '-I -O -B', '-I -B -W error')


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def profile(ml, model, keys, restricted):
    start = ml.now()
    w = {i:x for i,x in model.raw.items() if i in keys}
    for name in ('q','k','v','gate','up'):
        if name in w:
            w[name] = w[name]*model.g['na' if name in ('q','k','v') else 'nm']
    fold = ml.now()-start
    if restricted:
        r = ml.np.eye(model.d)
    else:
        r,w = ml.orth3(model.d,101,w)
    clock = dict(fold_s=fold, initial_with_fold_s=ml.now()-start)
    for k in range(1,6):
        if restricted:
            w,r,_ = ml.exact_gemma_step(model,w,r)
        else:
            w,r,_ = ml.residual_step(w,r)
        if k in ml.CHECK:
            clock[f'R{k}_s'] = ml.now()-start
    if 'v' in w:
        w,v,_,_ = ml.head_fit(model,w,5,not restricted)
        clock['R5V5_s'] = ml.now()-start
        clock['V_gram'] = ml.gram(v)
    clock['R_gram'] = ml.gram(r)
    clock['weights'] = sum(x.size for x in w.values())
    return clock


def isolated_clocks():
    sys.path.insert(0,str(ROOT))
    import run_strike_ml5 as ml
    ml.kernel = ml.helpers()
    ml.blas = ml.panel_init()
    ml.check_kernels()
    report = dict(
                  results_sha256=ml.digest((ROOT/'results_ml5.json').read_bytes()),
                  note='Cumulative CPU wall seconds for isolated fits, folding and transforming weights. '
                       'Excludes IO, Gram checks and RTN. Gemma exact restricted pure start, '
                       'Dory signed KH seed 101. Dory isolated clocks do not share R and are not gate runs.')
    for name in ('gemma','dory'):
        model = ml.Layers(name)
        if model.gem:
            report['Gemma_L0'] = profile(ml, model,model.raw,True)
        else:
            report['Dory_L1'] = profile(ml, model,('up','down'),False)
            report['Dory_L5'] = profile(ml, model,('q','k','v','o'),False)
    return report


def verify():
    if sys.executable != PY or any(os.environ.get(k) != v for k,v in ENV.items()):
        raise RuntimeError('wrong environment')
    sources = {p:sha((ROOT/p).read_bytes()) for p in
               (SRC.name,'kernels.cpp','PROTOCOL.md','verify_r4.py')}
    count = sum(isinstance(n,ast.Assert) for p in (SRC,Path(__file__))
                for n in ast.walk(ast.parse(p.read_bytes())))
    if count:
        raise RuntimeError('bare asserts')
    r4 = dict(env=ENV, python=PY, python_version=sys.version, sources_sha256=sources,
              bare_asserts=count,wall_limit_s=180,rss_limit_kib=6*1024**2, modes=[],
              json_byte_identical=True,stdout_byte_identical=True,pass_all=False)
    def record():
        (ROOT/'r4.json').write_text(json.dumps(r4,indent=2,sort_keys=True)+'\n')
    for i,flags in enumerate(MODES,1):
        out = ROOT / f'mode{i}.stdout'
        err = ROOT / f'mode{i}.stderr'
        with out.open('wb') as stdout, err.open('wb') as stderr:
            t0 = time.perf_counter_ns()
            proc = subprocess.Popen([PY,*flags.split(),str(SRC)],cwd=ROOT,stdout=stdout,stderr=stderr)
            _,status,usage = os.wait4(proc.pid,0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            wall = (time.perf_counter_ns()-t0)/1e9
        summary = dict(flags=flags, wall_s=wall, peak_rss_kib=usage.ru_maxrss,
                       stderr_bytes=err.stat().st_size,exit_code=proc.returncode)
        r4['modes'].append(summary)
        print(i,summary,flush=True)
        if proc.returncode or summary['stderr_bytes']:
            record()
            raise RuntimeError(f'check {err.name}')
        stdout = out.read_bytes()
        result = (ROOT/'results_ml5.json').read_bytes()
        if i==1:
            first_json,first_stdout = result,stdout
        summary.update(stdout_sha256=sha(stdout),stdout_bytes=len(stdout),json_sha256=sha(result),
                       json_bytes=len(result),timings=json.loads((ROOT/'timings_ml5.json').read_bytes()))
        r4['json_byte_identical'] &= result == first_json
        r4['stdout_byte_identical'] &= stdout == first_stdout
        record()
        if not (r4['json_byte_identical'] and r4['stdout_byte_identical']):
            (ROOT/'mode1.comparison.json').write_bytes(first_json)
            raise RuntimeError('byte mismatch')
        if wall>=r4["wall_limit_s"] or usage.ru_maxrss>=6*1024**2:
            raise RuntimeError('resource ceiling')
        if any(sha((ROOT/p).read_bytes())!=v for p,v in sources.items()):
            raise RuntimeError('source changed')
    r4['isolated_clocks'] = isolated_clocks()
    r4.update(pass_all=True,byte_identical=True)
    record()
    for i in range(1,4):
        for suffix in ('stdout','stderr'):
            (ROOT/f'mode{i}.{suffix}').unlink()
    (ROOT/'timings_ml5.json').unlink()


if __name__ == '__main__':
    verify()
