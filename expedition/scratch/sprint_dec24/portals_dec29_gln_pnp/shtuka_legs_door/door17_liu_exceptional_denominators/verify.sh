#!/bin/sh
set -eu
export LC_ALL=C CUDA_VISIBLE_DEVICES='' PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
v=verify_door17_exceptional_denominators.py
tmp=$(mktemp -d ./.door17.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

python3 -I -B -W error - "$v" > "$tmp/receipt" <<'PY'
import ast
import pathlib
import sys

path = pathlib.Path(sys.argv[1])
tree = ast.parse(path.read_bytes(), filename=str(path))
allowed = {
    "collections": {"Counter"},
    "fractions": {"Fraction"},
    "hashlib": {"sha256"},
    "itertools": {"product"},
    "math": {"comb", "factorial", "gcd", "lcm", "prod"},
}
for node in ast.walk(tree):
    if isinstance(node, (ast.Assert, ast.Import, ast.Div)):
        raise SystemExit(f"Forbidden AST node {type(node).__name__}")
    if isinstance(node, ast.ImportFrom):
        if node.level or any(a.asname or a.name not in allowed.get(node.module, set()) for a in node.names):
            raise SystemExit(f"Unexpected import on line {node.lineno}")
    if isinstance(node, ast.Constant) and type(node.value) not in (int, str, bool, type(None)):
        raise SystemExit(f"Non-exact literal on line {node.lineno}")
    if isinstance(node, ast.Name) and node.id in {"float", "complex", "eval", "exec", "compile", "__import__"}:
        raise SystemExit(f"Forbidden name on line {node.lineno}")
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow) and isinstance(node.right, ast.UnaryOp):
        raise SystemExit(f"Check exponent sign on line {node.lineno}")
print("Door 17 | Python", sys.version.split()[0], "| exact arithmetic")
print("AST PASS | stdlib allowlist | no assert, float or complex literals/constructors, or true division")
PY
sha256sum "$v" verify.sh >> "$tmp/receipt"
python3 -I -B "$v" > "$tmp/plain"
python3 -I -O -B "$v" > "$tmp/opt"
python3 -I -B -W error "$v" > "$tmp/warn"
cmp "$tmp/plain" "$tmp/opt"
cmp "$tmp/plain" "$tmp/warn"
{
    echo "python3 -I -B $v | exit 0"
    echo "python3 -I -O -B $v | exit 0"
    echo "python3 -I -B -W error $v | exit 0"
    (cd "$tmp" && sha256sum plain opt warn)
    echo "cmp plain opt | cmp plain warn | exit 0"
    echo "R4 PASS 3/3 | byte-identical | $(wc -c < "$tmp/plain") bytes per run"
} >> "$tmp/receipt"
mv "$tmp/plain" ORACLE.txt
mv "$tmp/receipt" VERIFICATION.txt
cat VERIFICATION.txt
