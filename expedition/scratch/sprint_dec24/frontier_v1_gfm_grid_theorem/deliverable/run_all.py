"""Rebuild and replay in a temporary directory. No generated files in the source tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES='', OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
           MKL_NUM_THREADS='1', LC_ALL='C')
PY = [sys.executable,'-I','-B']


def call(cmd,env=ENV):
    return subprocess.run(cmd,cwd=ROOT,env=env,check=True,text=True,stdout=subprocess.PIPE).stdout.strip()


def lean(tmp):
    src = (ROOT/'GFMTheorem.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',src):
        raise ValueError("unsupported declaration or proof")
    log = call(['lean','-o',tmp/'GFMTheorem.olean','GFMTheorem.lean'])
    if 'sorryAx' in log or 'warning:' in log or log.count('depends on axioms') < 11:
        raise ValueError(log)
    print(log,flush=True)
    print(call(['leanchecker','--fresh','-v','GFMTheorem'],dict(ENV,LEAN_PATH=str(tmp))),flush=True)


def task(name,*args):
    start = time.monotonic()
    out = call(PY+[name+'.py',*args])
    print(f'{name} ({time.monotonic()-start:.1f}s)',out if len(out)<800 else '',flush=True)
    return out


def validate_report(report,extended):
    frozen = json.loads((ROOT/('extended_results.json' if extended else 'results.json')).read_text())
    if report!=frozen:
        raise ValueError(f"benchmark results changed {report}")
    for name,d in report['survival'].items():
        if d['divergent'] or d['peak_current']>1+1e-9:
            raise ValueError(name)
        print(name, 'passed',d['passed'],'/',d['total'],'resynced',d['resync'],'median s',d['median_s'])


def suite(tmp,extended):
    lib = tmp/'kernel.so'
    call(['cc','-Wall','-Wextra','-Werror','-std=c11','-O3','-march=native','-ffp-contract=off',
          '-fno-math-errno','-fcx-limited-range','-fPIC','-shared','gfm_kernel.c','-lm','-o',lib])
    extra = ['--extended'] if extended else []
    report, traces = tmp/'report.json', tmp/'trajectories.json'
    # Launch independent processes. Each script uses its own interpreter and imports.
    with ThreadPoolExecutor(3) as pool:
        algebra = pool.submit(task,'symbolic_proof')
        primary = pool.submit(task,'certificate','certificates.json')
        stress = pool.submit(task,'adversarial',lib)
        summary = json.loads(task('benchmark',lib,tmp,*extra))
        validate_report(summary,extended)
        algebra.result()
        if json.loads(primary.result())['verified']!=46:
            raise ValueError("certificate set changed")
        if json.loads(stress.result())!=json.loads((ROOT/'adversarial_results.json').read_text()):
            raise ValueError("adversarial results changed")
        checks = pool.submit(task,'independent_verifier','certificates.json',traces,report)
        task('negative_controls',traces,report)
        iv = json.loads(checks.result())
        if iv['certificates']!=46 or iv['trajectories_verified']!=196 or iv['cleared']!=24:
            raise ValueError("incomplete evidence")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--extended',action='store_true',help='include additional sweeps and ablations')
    parser.add_argument('--lean',action='store_true',help='only compile and replay the Lean module')
    opts = parser.parse_args()
    start = time.monotonic()
    if (ROOT/'SHA256SUMS').exists():
        call(['sha256sum','--check','--quiet','SHA256SUMS'])
    with tempfile.TemporaryDirectory(prefix='gfm-') as tmp:
        if opts.lean:
            lean(Path(tmp))
        else:
            suite(Path(tmp),opts.extended)
    print(f'PASS in {time.monotonic()-start:.2f} s')


if __name__=='__main__':
    main()
