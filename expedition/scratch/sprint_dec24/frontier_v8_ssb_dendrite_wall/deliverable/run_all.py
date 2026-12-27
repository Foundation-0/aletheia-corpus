#!/usr/bin/env python3
"""Rebuild every number in a temporary folder, verify it, and compare it with the shipped files.

  python3 -I -B run_all.py            rebuild, verify, compare
  python3 -I -B run_all.py --keep     same, then replace the shipped JSON files
Needs numpy, scipy and sympy.  Set SSB_PYTHON to pick an interpreter.  No GPU, at most 4 worker processes.
"""
import argparse
import ast
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
OUTPUTS = ('results.json', 'profiles.json', 'verification.json')
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES='', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
NEEDS = ('numpy', 'scipy', 'sympy')


def stop(msg):
    raise SystemExit('FAILED: ' + msg)


def interpreter():
    if all(importlib.util.find_spec(k) for k in NEEDS):
        return sys.executable
    named = os.environ.get('SSB_PYTHON')
    found = [Path(named)] if named else sorted((Path.home()/'.venvs').glob('*/bin/python3'))
    for p in found:
        if p.is_file() and subprocess.run([p, '-I', '-c', 'import ' + ', '.join(NEEDS)], capture_output=True).returncode == 0:
            print('Using a virtual environment that has numpy, scipy and sympy.', flush=True)
            return str(p)
    return stop('install numpy, scipy and sympy, or point SSB_PYTHON at an interpreter that has them')


def flags():
    out = ['-I', '-B'] + ['-O']*sys.flags.optimize
    for w in sys.warnoptions:
        out += ['-W', w]
    return out


def static_checks():
    for p in sorted(ROOT.glob('*.py')):
        tree = ast.parse(p.read_text())
        if any(isinstance(n, ast.Assert) for n in ast.walk(tree)):
            stop(f'{p.name} contains a bare assertion, which -O would remove')
        if p.name == 'independent_verifier.py':
            names = {a.name for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names}
            names |= {n.module for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)}
            if any('coupled_ccd_solver' in str(n) for n in names):
                stop('the verifier imports the solver')
    lean = re.sub(r'/-.*?-/|--[^\n]*', '', (ROOT/'CurrentLimit.lean').read_text(), flags=re.S)
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b', lean):
        stop('unfinished Lean proof')


def compare(a, b, path):
    if isinstance(a, (int, float)) and isinstance(b, (int, float)) and not isinstance(a, bool):
        if not math.isclose(a, b, rel_tol=1e-6, abs_tol=1e-9):
            stop(f'{path} differs: {a} rebuilt, {b} shipped')
    elif type(a) is not type(b):
        stop(f'{path} changed type')
    elif isinstance(a, dict):
        if a.keys() != b.keys():
            stop(f'{path} changed keys')
        for k in a:
            compare(a[k], b[k], f'{path}.{k}')
    elif isinstance(a, list):
        if len(a) != len(b):
            stop(f'{path} changed length')
        for i, (v, w) in enumerate(zip(a, b)):
            compare(v, w, f'{path}[{i}]')
    elif a != b:
        stop(f'{path} differs')


def check_sums():
    sums = ROOT/'SHA256SUMS'
    listed = dict(reversed(line.split(None, 1)) for line in sums.read_text().splitlines())
    here = {p.name for p in ROOT.iterdir() if p.is_file() and p != sums}
    if set(listed) != here:
        stop(f'SHA256SUMS and the folder disagree on {sorted(set(listed) ^ here)}')
    for name, want in listed.items():
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != want:
            stop(f'{name} does not match SHA256SUMS')
    print(f'SHA256SUMS matches {len(listed)} files', flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    cli.add_argument('--keep', action='store_true')
    cli.add_argument('--workers', type=int, default=4)
    args = cli.parse_args()
    t0 = time.monotonic()
    static_checks()
    if not args.keep:
        check_sums()
    py = [interpreter(), *flags()]
    with TemporaryDirectory() as tmp:
        for cmd in (['coupled_ccd_solver.py', '--out', tmp, '--workers', str(max(1, min(args.workers, 4)))],
                    ['independent_verifier.py', '--data', tmp, '--out', tmp]):
            if subprocess.run([*py, str(ROOT/cmd[0]), *cmd[1:]], env=ENV).returncode:
                stop(cmd[0])
        for name in OUTPUTS:
            if args.keep:
                shutil.copyfile(Path(tmp)/name, ROOT/name)
            else:
                compare(json.loads((Path(tmp)/name).read_text()), json.loads((ROOT/name).read_text()), name)
            print(('saved ' if args.keep else 'reproduced ') + name, flush=True)
    print(f'ALL CHECKS PASS in {time.monotonic() - t0:.1f} s')


if __name__ == '__main__':
    main()
