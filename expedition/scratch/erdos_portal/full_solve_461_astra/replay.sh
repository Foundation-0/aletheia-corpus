#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYCACHE=0
mkdir -p logs
check_mode() {
    local mode=$1 oracle
    shift
    for oracle in direct crt; do
        timeout -k 5 45 python3 "$@" "oracle_${oracle}.py" > "logs/${oracle}_${mode}.txt"
        test "$(wc -l < "logs/${oracle}_${mode}.txt")" -eq 32
        cmp logs/direct_base.txt "logs/${oracle}_${mode}.txt"
    done
}
check_mode base -I -B
check_mode opt -I -O -B
check_mode warnings -I -B -W error
timeout -k 5 10 python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path
for f in Path('.').glob('oracle_*.py'):
    for node in ast.walk(ast.parse(f.read_bytes())):
        if isinstance(node, (ast.Assert, ast.Div)):
            raise ValueError((f, node))
        if isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            raise ValueError((f, node))
        if isinstance(node, ast.Name) and node.id in ('float', 'complex'):
            raise ValueError((f, node))
if any(Path('.').rglob('*.pyc')) or any(Path('.').rglob('__pycache__')):
    raise ValueError("Python cache present")
PY
sha256sum logs/direct_base.txt
echo "32 finite cases, 32 negative controls per oracle, 3/3 parity, no Python caches"
