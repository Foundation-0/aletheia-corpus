#!/usr/bin/env python3
"""Rebuild into temporary storage. Use --keep to replace generated JSON after success."""
import argparse
import ast
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent
OUTPUTS = ('theory_results', 'benchmark_results', 'profiles', 'verification_results',
           'nacl', 'r2_audit_results')
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES='', OMP_NUM_THREADS='1',
           OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')


def interpreter():
    if all(importlib.util.find_spec(k) for k in ('sympy', 'numpy', 'scipy')):
        return sys.executable
    alt = Path.home()/'.venvs'/'aletheia-gpu'/'bin'/'python3'
    if alt.is_file():
        print('Using the existing scientific Python environment.', flush=True)
        return str(alt)
    raise SystemExit('Install numpy, scipy and sympy in the active Python environment.')


def compare(a, b, path):
    if type(a) is not type(b):
        raise ValueError(f'{path} type mismatch')
    if isinstance(a, dict) and a.keys() == b.keys():
        for k in a:
            compare(a[k], b[k], f'{path}.{k}')
    elif isinstance(a, list) and len(a) == len(b):
        for i, (v, w) in enumerate(zip(a, b)):
            compare(v, w, f'{path}[{i}]')
    elif isinstance(a, float):
        if not math.isfinite(a) or not math.isclose(a, b, rel_tol=2e-9, abs_tol=2e-11):
            raise ValueError(f'{path} differs ({a} vs {b})')
    elif a != b:
        raise ValueError(f'{path} differs')


def check_lean(tmp):
    name = 'DesalinationSecondLaw'
    src = (ROOT/(name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b', src):
        raise ValueError('unverified proof')
    result = subprocess.run(['lean', '-o', tmp/(name+'.olean'), name+'.lean'], cwd=ROOT,
                            check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    axioms = re.findall(r'depends on axioms: \[([^\]]*)\]', result.stdout)
    if (len(axioms) != 14 or 'warning:' in result.stdout or
            any(set(row.split(', '))-{'propext', 'Classical.choice', 'Quot.sound'} for row in axioms)):
        raise ValueError('Lean dependencies')
    checker = Path.home()/'.local'/'bin'/'leanchecker'
    subprocess.run([checker if checker.is_file() else 'leanchecker', '--fresh', '-v', name],
                   cwd=ROOT, check=True, env=dict(ENV, LEAN_PATH=str(tmp)))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--keep', action='store_true')
    cli.add_argument('--lean', action='store_true')
    args = cli.parse_args()
    start = time.monotonic()
    for p in ROOT.glob('*.py'):
        if any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(p.read_text()))):
            raise ValueError(f'bare assertion in {p.name}')
    py = [interpreter(), '-I', '-B'] + ['-O']*sys.flags.optimize
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        commands = [('second_law_icp_theory.py', tmp/'theory_results.json'),
                    ('coupled_oaro_zld_solver.py', tmp),
                    ('independent_thermo_verifier.py', tmp/'profiles.json', tmp/'verification_results.json'),
                    ('r2_adversarial_audit.py', tmp, tmp/'r2_audit_results.json')]
        for cmd in commands:
            print(f'Running {cmd[0]} (optimization {sys.flags.optimize})', flush=True)
            subprocess.run([*py, *cmd], cwd=ROOT, env=ENV, check=True)
        if args.lean:
            check_lean(tmp)
        for name in OUTPUTS:
            output = name+'.json'
            if args.keep:
                shutil.copyfile(tmp/output, ROOT/output)
            else:
                compare(json.loads((tmp/output).read_text()), json.loads((ROOT/output).read_text()), name)
            print(('Saved ' if args.keep else 'Reproduced ')+output)
    print(f'ALL PASS in {time.monotonic()-start:.1f} s')


if __name__ == '__main__':
    main()
