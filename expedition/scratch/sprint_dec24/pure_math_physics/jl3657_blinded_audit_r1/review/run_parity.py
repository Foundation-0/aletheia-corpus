"""Run all four audit targets and preserve the exact stdout and stderr streams."""
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
SNAP = Path.home()/'.cache/aletheia-snaps/jl3657_jung_lew_blinded_r1'
REC = HERE / 'receipts'
TEMP = HERE / 'tmp'
MODES = {'plain': '-I -B', 'optimized': '-I -O -B', 'warnings': '-I -B -W error'}
INPUTS = [SNAP/name for name in ('mutate_jung_lew_3657.py', 'verify_jung_lew_3657.py',
                                  'independent_recheck.py')] + [HERE/'referee_recheck.py']


def run(path, label):
    flags = MODES[label]
    t0 = time.monotonic_ns()
    result = subprocess.run([sys.executable, *flags.split(), path.name], cwd=path.parent,
                             capture_output=True, env=dict(os.environ, CUDA_VISIBLE_DEVICES="",
                                                          TMPDIR=str(TEMP), PYTHONDONTWRITEBYTECODE="1",
                                                          LC_ALL="C"))
    duration = (time.monotonic_ns()-t0)//1000000
    (REC/f'{path.stem}.{label}.out').write_bytes(result.stdout)
    (REC/f'{path.stem}.{label}.err').write_bytes(result.stderr)
    details = {'mode': flags, 'rc': result.returncode, 'stderr':len(result.stderr),
               'stdout':len(result.stdout), 'sha256':sha256(result.stdout).hexdigest(),
               'wall_ms':duration}
    print(path.name, details, flush=True)
    return details, result.stdout


def main():
    REC.mkdir(exist_ok=True)
    TEMP.mkdir(exist_ok=True)
    targets = [p for p in INPUTS if not sys.argv[1:] or p.stem in sys.argv[1:]]
    if not targets:
        raise ValueError('No targets selected')
    previous = json.loads((SNAP/'R4_PARITY.json').read_text())['scripts']
    with ThreadPoolExecutor(max_workers=6) as pool:
        jobs = {(p, k): pool.submit(run, p, k) for p in targets for k in MODES}
        for p in targets:
            data = p.read_bytes()
            nodes = list(ast.walk(ast.parse(data)))
            code_hash = sha256(data).hexdigest()
            checks = dict(source=code_hash, python=sys.version, ast_assert=sum(isinstance(n, ast.Assert) for n in nodes),
                          ast_float=sum(isinstance(n, ast.Constant) and type(n.value) is float for n in nodes),
                          divisions=[n.lineno for n in nodes if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div)])
            rows = [jobs[p, k].result() for k in MODES]
            checks['runs'] = [r for r, out in rows]
            checks['identical'] = len({out for _, out in rows}) == 1
            if p.name in previous:
                past = previous[p.name]
                checks['script_matches_record'] = code_hash == past['script_sha256']
                checks['stdout_matches_record'] = all(past['modes'][r['mode']]['stdout_sha256'] == r['sha256']
                                                       for r, out in rows)
            print(p.name, checks, flush=True)
            (REC/f'{p.stem}.json').write_text(json.dumps(checks, indent=2)+'\n')
            if (not checks['identical'] or checks['ast_assert'] or checks['ast_float']
                or data != p.read_bytes() or any(r['rc'] or r['stderr'] or not out for r, out in rows)):
                raise SystemExit('R4 or AST failure in '+p.name)


if __name__ == '__main__':
    main()
