#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYCACHE=0
mkdir -p replays
files=(clocks.py coding.py core.py quaternary.py)
python3 -I -B -W error - "${files[@]}" <<'PY'
import ast
import pathlib
import sys
for f in sys.argv[1:]:
    for n in ast.walk(ast.parse(pathlib.Path(f).read_bytes(), f)):
        if (isinstance(n, ast.Assert) or
                isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)) or
                isinstance(n, ast.Name) and n.id in ('float', 'complex')):
            raise ValueError((f, n.lineno))
if list(pathlib.Path('.').rglob('__pycache__')):
    raise ValueError('unexpected bytecode directory')
PY
for f in "${files[@]}"; do
    python3 -I -B "$f" > "replays/$f.plain"
    python3 -I -O -B "$f" > "replays/$f.optimized"
    python3 -I -B -W error "$f" > "replays/$f.strict"
    cmp "replays/$f.plain" "replays/$f.optimized"
    cmp "replays/$f.plain" "replays/$f.strict"
    sha256sum "$f" "replays/$f.plain"
done
test -z "$(find . -name __pycache__ -print -quit)"
echo 'PASS 3 modes with byte-identical stdout per witness, PYCACHE=0'
