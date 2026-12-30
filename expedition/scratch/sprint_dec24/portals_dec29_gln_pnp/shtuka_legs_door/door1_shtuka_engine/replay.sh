#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
name=verify_shtuka_legs_toy_engine.py
python3 -I -B - "$name" <<'PY'
import ast
from pathlib import Path
import sys
tree = ast.parse(Path(sys.argv[1]).read_bytes())
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise SystemExit(f'bare assertion on line {node.lineno}')
    if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
        raise SystemExit(f'inexact literal on line {node.lineno}')
    if isinstance(node, ast.Name) and node.id in {'float', 'complex'}:
        raise SystemExit(f'inexact type on line {node.lineno}')
PY
mkdir -p evidence
python3 -I -B "$name" > evidence/normal.txt
python3 -I -O -B "$name" > evidence/optimized.txt
python3 -I -B -W error "$name" > evidence/warnings.txt
cmp evidence/normal.txt evidence/optimized.txt
cmp evidence/normal.txt evidence/warnings.txt
sha256sum evidence/{normal,optimized,warnings}.txt > evidence/R4.sha256
sha256sum -c evidence/R4.sha256
cat evidence/normal.txt evidence/R4.sha256
