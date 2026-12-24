#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
for mode in normal optimized warnings; do
    flags=(-I -B)
    case $mode in
        optimized) flags+=(-O) ;;
        warnings) flags+=(-W error) ;;
    esac
    a=$(timeout -k 5 240 python3 "${flags[@]}" oracle_a.py)
    b=$(timeout -k 5 240 python3 "${flags[@]}" oracle_b.py)
    c=$(timeout -k 5 60 python3 "${flags[@]}" controls.py)
    if [[ $a != "$b" ]]; then
        printf 'Oracle disagreement in %s\n' "$mode" >&2
        exit 1
    fi
    if [[ $mode == normal ]]; then
        baseline=$a
        neg=$c
        printf '%s\n%s\n' "$a" "$c"
    elif [[ $a != "$baseline" || $c != "$neg" ]]; then
        printf 'R4 mismatch in %s\n' "$mode" >&2
        exit 1
    fi
    printf 'PASS %s\n' "$mode"
done
timeout -k 5 15 python3 -I -B - <<'PY'
import ast
from pathlib import Path
for p in Path(".").glob("*.py"):
    for x in ast.walk(ast.parse(p.read_bytes())):
        if (isinstance(x, (ast.Assert, ast.Div)) or
                isinstance(x, ast.Constant) and isinstance(x.value, (float, complex)) or
                isinstance(x, ast.Name) and x.id in ("float", "complex")):
            raise SystemExit("noninteger or assert in " + str(p))
if any(Path(".").rglob("__pycache__")) or any(Path(".").rglob("*.py[co]")):
    raise SystemExit("bytecode artifact")
print("core floats=0; bare asserts=0; pycache=0")
PY
