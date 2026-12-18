#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification
for mode in isolated optimized warnings; do
    case "$mode" in
        isolated) options=(-I -B) ;;
        optimized) options=(-I -O -B) ;;
        warnings) options=(-I -B -W error) ;;
    esac
    for tag in a b c d; do
        file="verification/$mode-$tag.txt"
        timeout -k 5 60 python3 "${options[@]}" "oracle_$tag.py" >"$file"
        cmp "verification/isolated-$tag.txt" "$file"
        grep -qx 'negative_controls=32/32' "$file"
    done
    cmp "verification/$mode-a.txt" "verification/$mode-b.txt"
    cmp "verification/$mode-c.txt" "verification/$mode-d.txt"
    echo "$mode PASS"
done
timeout -k 5 30 python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path
for f in Path().glob('oracle_?.py'):
    for n in ast.walk(ast.parse(f.read_text())):
        if isinstance(n, (ast.Assert,ast.Div)) or (isinstance(n,ast.Constant) and type(n.value) is float):
            raise RuntimeError((f,n))
        if isinstance(n,ast.Name) and n.id == 'float':
            raise RuntimeError((f,n))
if any(Path().rglob('__pycache__')) or any(Path().rglob('*.pyc')):
    raise RuntimeError("cache")
print("AST and cache checks PASS")
PY
cat verification/isolated-{a,c}.txt
