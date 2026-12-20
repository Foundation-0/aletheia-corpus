#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
files=(verify_fb02_tropical_farkas_z5.py verify_fb13_erdos311_variational.py verify_fb15_alkashi_sturm_radix60.py)
python3 -I -B -W error - "${files[@]}" <<'PY'
import ast
import sys
from pathlib import Path
print(sys.version.split()[0])
for path in sys.argv[1:]:
    tree = ast.parse(Path(path).read_text(encoding="utf8"))
    for node in ast.walk(tree):
        if (isinstance(node, ast.Assert) or
            isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)) or
            isinstance(node, ast.Name) and node.id in {"float","complex","assert"}):
            raise SystemExit(f"{path} rejected at line {node.lineno}")
print("AST scan PASS")
PY
for file in "${files[@]}"; do
    sha256sum "$file"
    python3 -I -B "$file" > "$out/base"
    python3 -I -O -B "$file" > "$out/opt"
    python3 -I -B -W error "$file" > "$out/warn"
    cmp "$out/base" "$out/opt"
    cmp "$out/base" "$out/warn"
    cat "$out/base"
    echo "3/3 identical stdout"
done
