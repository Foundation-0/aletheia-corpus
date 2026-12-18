#!/usr/bin/env bash
# Recheck delivered outputs offline. Regeneration commands appear in REPORT.md.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
(
    cd compute
    sha256sum --check SHA256SUMS
    cmp pairs_1e12.txt reflected_1e12.txt
    cmp pairs_1e12.txt ../data/jain.txt
    grep -Fx 'NEGATIVE_CONTROLS=39/39' audit.log
    test "$(grep -c '^PASS neg ' audit.log)" -eq 39
    grep -Fx 'R4_PARITY=3/3' parity.log
    grep -Fx 'PASS 167 small cutoffs through 40322 pairs 45' boundaries.log
    timeout -k 5 60 python3 -IB combine.py 1000000000000 prime_1e12.hits | cmp - pairs_1e12.txt
)
for mode in '-IB' '-IBO' '-IBWerror'; do
    timeout -k 5 60 python3 "$mode" data/structure.py | cmp - data/structure.log
done
echo 'Structure analysis parity 3/3'
timeout -k 5 30 python3 -IB - <<'PY'
import ast
import re
from pathlib import Path
from hashlib import sha256

def check(cond, msg):
    if not cond:
        raise ValueError(msg)

prior = Path('../full_solve_1073')
inventory = Path('prior_inventory.txt').read_text().splitlines()
for line in inventory:
    file,size,digest,*_ = line.split()
    data=(prior/file).read_bytes()
    check(len(data)==int(size) and sha256(data).hexdigest()==digest,file)
print("Prior files checked",len(inventory))

scripts = sorted(Path('compute').glob('*.py'))+list(Path('data').glob('*.py'))
for f in scripts:
    tree=ast.parse(f.read_text())
    for node in ast.walk(tree):
        check(not isinstance(node,ast.Assert), (f,node))
        if isinstance(node,ast.Constant):
            check(not isinstance(node.value,(float,complex)),(f,node))
        if isinstance(node,ast.Name):
            check(node.id not in {'float','complex','eval','exec'},(f,node))
        if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Div):
            # The scripts use / for pathlib joins only.
            check(isinstance(node.right,(ast.Constant,ast.JoinedStr,ast.BinOp)) and
                  any(isinstance(v,ast.Constant) and isinstance(v.value,str)
                      for v in ast.walk(node.right)),(f,ast.unparse(node)))
        if isinstance(node,ast.AugAssign):
            check(not isinstance(node.op,ast.Div), (f,node))
cc = sorted(Path('compute').glob('*.c')) + sorted(Path('compute').glob('*.cpp'))
for f in cc:
    s=re.sub(r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"', '',f.read_text(), flags=re.S)
    check(not re.search(r'\b(?:assert|float|double|sqrt|pow|log)\b|(?<!\w)(?:\d+\.\d*|\.\d+|\d+[eE][+-]?\d+)',s), f)
print("C and C++ sources",len(cc),"Python sources",len(scripts))
print("CORE_FLOATS=0\nBARE_ASSERTS=0")
PY
if find . \( -name __pycache__ -o -name '*.pyc' \) -print | grep .; then exit 1; fi
echo 'PYCACHE=0'
(
    cd lean
    sha256sum --check sources.sha256
    if grep -nE '\b(sorry|admit|axiom|native_decide)\b' *.lean; then exit 1; fi
    grep -F 'Build completed successfully' build.log
    grep -Fx 'lake build RC=0' results.log
    grep -Fx 'lake env leanchecker --fresh -v Astra1073 RC=0' results.log
    grep -Fx 'replaying Astra1073 with --fresh' checker.log
)

