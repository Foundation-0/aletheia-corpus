#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for mode in isolated optimized warnings; do
    case "$mode" in
        isolated) opts=(-I -B);;
        optimized) opts=(-I -B -O);;
        warnings) opts=(-I -B -W error);;
    esac
    for entry in axis_search:search independent:independent affine_grid:affine affine_basis:basis; do
        timeout -k 5 120 python3 "${opts[@]}" "${entry%:*}.py" | cmp - "${entry#*:}.json"
    done
    s=$(timeout -k 5 40 python3 "${opts[@]}" controls.py)
    test "$s" = 'negative_controls=29/29 positive_controls=22/22'
    printf '%s PASS %s\n' "$mode" "$s"
done
timeout -k 5 20 python3 -I -B -W error - <<'PY'
import ast
import json
from pathlib import Path
r = Path.cwd()
def data(name):
    return json.loads((r / name).read_text())
expected = [[k, m, False] for k in range(7, 17) for m in range(k+1, 2*k+2)]
a = [[z['k'], z['m'], z['survives']] for z in data('search.json')]
b = data('independent.json')
if a != expected or b != expected or any(v[-1] is not False for v in a+b):
    raise ValueError('regular-core decision mismatch')
if data('affine.json') != data('basis.json') or data('basis.json') != [[10,156,1135,0],[11,158,1120,0],[12,566,4348,0]]:
    raise ValueError('affine census mismatch')
for file in r.glob('*.py'):
    for node in ast.walk(ast.parse(file.read_text())):
        if isinstance(node, (ast.Assert, ast.Div)) or (isinstance(node, ast.Constant) and type(node.value) in (float,complex)) or (isinstance(node, ast.Name) and node.id in ('float','complex')):
            raise ValueError((file, node))
if any(r.rglob('__pycache__')) or any(r.rglob('*.pyc')):
    raise ValueError('unexpected bytecode')
print('125 regular-core decisions; 880 affine orbits; cross-oracle comparisons, AST and cache checks PASS')
PY
