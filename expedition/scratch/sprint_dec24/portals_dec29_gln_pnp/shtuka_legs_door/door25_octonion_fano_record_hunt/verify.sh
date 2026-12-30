#!/bin/sh
set -eu
export CUDA_VISIBLE_DEVICES=""
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
v=verify_door25_tensor_records.py
python3 -I -B -W error - "$v" <<'PY' > "$tmp/receipt"
import ast
from pathlib import Path
import sys
tree=ast.parse(Path(sys.argv[1]).read_text())
for node in ast.walk(tree):
    if isinstance(node,(ast.Assert,ast.Div,ast.AsyncFunctionDef)):
        raise SystemExit('forbidden verifier syntax')
    if isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)):
        raise SystemExit('inexact literal')
    if isinstance(node,ast.Name) and node.id in ('float','complex','exec','eval','__import__'):
        raise SystemExit('forbidden name')
    if isinstance(node,(ast.ImportFrom,ast.Import)):
        modules=[node.module] if isinstance(node,ast.ImportFrom) else [a.name for a in node.names]
        if set(modules)-{'fractions','json','itertools','hashlib','math','pathlib'}:
            raise SystemExit('unexpected dependency')
print('AST PASS   no assert, floating or complex literals, true division, or non-stdlib imports')
print('CPU only   CUDA_VISIBLE_DEVICES empty')
PY
python3 -I -B "$v" > "$tmp/basic"
python3 -I -O -B "$v" > "$tmp/optimized"
python3 -I -B -W error "$v" > "$tmp/warnings"
cmp "$tmp/basic" "$tmp/optimized"
cmp "$tmp/basic" "$tmp/warnings"
python3 -I -B -W error - "$v" <<'PY' >> "$tmp/receipt"
import json,runpy,sys
from pathlib import Path
from copy import deepcopy
v=runpy.run_path(sys.argv[1])
data=json.loads(Path('schemes_door25.json').read_bytes())
def must_fail(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise SystemExit('negative control failed')
for name,S in data['schemes'].items():
    L=v['decode'](name,S)
    op=v[dict(O='compact',F='fano',Z='zorn',S='split',H='hamilton')[name[0]]]
    target=v['table'](op,len(S['U']))
    # Negate the entire left factor matrix. This preserves costs and shape.
    alt=deepcopy(S)
    alt['U']=[[-x for x in row] for row in S['U']]
    must_fail(v['exact'],name,v['decode'](name,alt),target)
    for x in (0,-1,True):
        alt=deepcopy(S)
        alt['d'][0]=x
        must_fail(v['decode'],name,alt)
    alt=deepcopy(S)
    alt['additions']['cse_total']+=1
    must_fail(v['decode'],name,alt)
    alt=deepcopy(S)
    alt['signed_pairs'][0].append([0,0,1])
    must_fail(v['decode'],name,alt)
    if name in data['lifts']:
        lift=deepcopy(data['lifts'][name])
        lift['seed'][0][0][0]^=1
        must_fail(v['check_lift'],name,S,lift,target)
for rowset,r in [([[1,1],[1,1]],1),([[1,1],[1,0]],2),([[0,2,3],[1,2,3],[2,4,6]],2)]:
    v['need'](v['rank_exact'](rowset)==r,'pivot test')
print('Negative controls PASS   6 per list plus two mutated lift seeds')
print('Exact elimination regression cases PASS')
PY
{
  echo 'python3 -I -B PASS'
  echo 'python3 -I -O -B PASS'
  echo 'python3 -I -B -W error PASS'
  echo 'cmp basic optimized PASS'
  echo 'cmp basic warnings PASS'
  echo 'R4 3/3 byte-identical'
  sha256sum "$v" schemes_door25.json
  sha256sum "$tmp/basic" | sed 's/ .*/  verify_stdout.txt/'
} >> "$tmp/receipt"
cp "$tmp/basic" verify_stdout.txt
cp "$tmp/receipt" verify_receipt.txt
cat verify_stdout.txt verify_receipt.txt
