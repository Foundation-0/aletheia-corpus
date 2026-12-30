"""Capture independent R4 and audit exact-arithmetic syntax in all checkers."""
import ast
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

BASE = Path('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/nc_sos_bell_blinded_r1')
CHECK = Path('blinded_recheck_nc_sos_bell.py')


def syntax(p):
    tree = ast.parse(p.read_bytes(),filename=p.name)
    bad = []
    imports = []
    for t in ast.walk(tree):
        if isinstance(t,ast.Import):
            imports.extend(alias.name for alias in t.names)
        if isinstance(t,ast.ImportFrom):
            imports.append('.'*t.level+(t.module or ''))
            if any(alias.name in ('sqrt','float','complex','pow') for alias in t.names):
                bad.append(t.lineno)
        if (isinstance(t,ast.Assert)
            or isinstance(t,ast.Constant) and type(t.value).__name__ in ('float','complex')
            or isinstance(t,(ast.BinOp,ast.AugAssign)) and isinstance(t.op,(ast.Div,ast.Pow))
            or isinstance(t,ast.Name) and t.id in ('float','complex','numpy','scipy','sqrt','pow')
            or isinstance(t,ast.Attribute) and t.attr in ('sqrt','__float__','__truediv__','__pow__')):
            bad.append(t.lineno)
    if bad or any(i.split('.')[0] not in sys.stdlib_module_names or i in ('numpy','scipy') for i in imports):
        raise RuntimeError((p.name,bad,imports))
    return dict(sha256=hashlib.sha256(p.read_bytes()).hexdigest(),imports=imports,violations=bad)


def run():
    os.environ.update(CUDA_VISIBLE_DEVICES='',PYTHONDONTWRITEBYTECODE='1',LC_ALL='C')
    paths = [CHECK,BASE/'verify_nc_sos_bell.py',BASE/'independent_recheck.py']
    report = dict(ast={p.name:syntax(p) for p in paths},python=sys.version.split()[0],runs=[])
    psd = runpy.run_path(str(CHECK))['psd']
    controls = []
    for label,m,expected in [
        ('asymmetric',[[1,1],[0,1]],'asymmetric matrix'),
        ('zero_then_nonzero',[[0,1],[1,1]],'nonzero Schur row'),
        ('interior_zero',[[1,0,1],[0,1,1],[1,1,1]],'nonzero Schur row'),
        ('negative',[[1,2],[2,1]],'negative Schur pivot'),
        ('rank_one',[[1,1],[1,1]],1),
        ('zero',[[0,0],[0,0]],0)]:
        try:
            actual = psd(m)['rank']
        except ValueError as exc:
            actual = str(exc)
        if actual != expected:
            raise RuntimeError((label,actual,expected))
        controls.append({'case':label,'expected':expected,'actual':actual})
    report['independent_psd_controls'] = controls
    out = None
    for flags in ('-I -B','-I -O -B','-I -B -W error'):
        proc = subprocess.run([sys.executable,*flags.split(),str(CHECK)],capture_output=True)
        if proc.returncode or proc.stderr or (out is not None and out!=proc.stdout):
            raise RuntimeError((flags,proc.returncode,proc.stderr))
        out = proc.stdout
        report['runs'].append(dict(flags=flags,exit=proc.returncode,stderr_bytes=len(proc.stderr),
                                  stdout_bytes=len(out),stdout_sha256=hashlib.sha256(out).hexdigest()))
    report['byte_identical_stdout'] = True
    report['totals'] = json.loads(out)['totals']
    Path('blinded_recheck_report.json').write_bytes(out)
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=='__main__':
    run()
