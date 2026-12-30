#!/bin/sh
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
sha256sum --check --strict --quiet SHA256SUMS
python3 -I -B -W error verify_scope.py
python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path
import hashlib
import subprocess
import sys

script = Path('verify_door27_convergence.py')
tree = ast.parse(script.read_bytes(), filename=str(script))
modules = {'fractions','math','itertools','hashlib','json'}
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise SystemExit(f'bare assert at {node.lineno}')
    if isinstance(node, ast.Constant) and type(node.value) in (float,complex):
        raise SystemExit(f'inexact literal at {node.lineno}')
    if isinstance(node, ast.ImportFrom) and (node.level or node.module not in modules):
        raise SystemExit(f'unexpected import at {node.lineno}')
    if isinstance(node, ast.Import) and any(n.name not in modules for n in node.names):
        raise SystemExit(f'unexpected import at {node.lineno}')
    if isinstance(node, ast.Call) and isinstance(node.func,ast.Name) and node.func.id in {
            'eval','exec','compile','__import__','float','complex','open'}:
        raise SystemExit(f'unexpected call at {node.lineno}')
ref=Path('verification.txt').read_bytes()
if not ref or not ref.splitlines()[-1].startswith(b'DOOR 27 PASS'):
    raise SystemExit('missing reference verdict')
outs=[]
for opts in ([],['-O'],['-W','error']):
    result=subprocess.run([sys.executable,'-I','-B',*opts,str(script)],capture_output=True)
    if result.returncode or result.stderr:
        sys.stderr.buffer.write(result.stderr)
        raise SystemExit(f'failed mode {opts!r} with exit {result.returncode}')
    outs.append(result.stdout)
if not (outs[0]==outs[1]==outs[2]==ref):
    raise SystemExit('replay output mismatch')
print(ref.decode(),end='')
print('R4 PASS | 3/3 byte-identical | 0 assert nodes |',len(ref),'bytes | SHA-256',hashlib.sha256(ref).hexdigest())
PY
echo "SHA256SUMS PASS"
