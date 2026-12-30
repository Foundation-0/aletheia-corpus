#!/bin/sh
set -eu
export LC_ALL=C CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
v=verify_door21_killing_cartan_collapse.py
tmp=$(mktemp -d ./.r4.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
python3 -I -B -W error - "$v" > "$tmp/receipt" <<'PY'
import ast
import os
import pathlib
import sys
src = pathlib.Path(sys.argv[1])
allowed = {
    "collections": {"Counter", "defaultdict"},
    "fractions": {"Fraction"},
    "functools": {"lru_cache"},
    "hashlib": {"sha256"},
    "itertools": {"combinations", "product"},
    "math": {"comb", "factorial", "gcd", "prod"},
    "os": {"environ"},
}
for node in ast.walk(ast.parse(src.read_bytes(),filename=str(src))):
    if isinstance(node,(ast.Assert,ast.Import,ast.Div)):
        raise SystemExit("Forbidden syntax " + type(node).__name__)
    if isinstance(node,ast.ImportFrom):
        if node.level or any(a.asname or a.name not in allowed.get(node.module,()) for a in node.names):
            raise SystemExit(f"Disallowed import at {node.lineno}")
    if isinstance(node,ast.Name) and node.id in {"float","complex","__import__","eval","exec","compile","__debug__"}:
        raise SystemExit(f"Disallowed name at {node.lineno}")
    if isinstance(node,ast.Constant) and type(node.value) not in (str, int, bool, type(None)):
        raise SystemExit(f"Non-exact literal at {node.lineno}")
    if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Pow) and isinstance(node.right,ast.UnaryOp):
        raise SystemExit(f"Check exponent sign at {node.lineno}")
print("Door 21 | Python",sys.version.split()[0],"| CUDA_VISIBLE_DEVICES empty | CPU")
print("AST PASS | import allowlist | no asserts, true division, floating or complex literals or constructors")
print("Extended E8 tests enabled",os.environ.get("DOOR21_REFINE")=="1")
PY
sha256sum "$v" verify.sh >> "$tmp/receipt"
nice -n 12 python3 -I -B "$v" > "$tmp/plain" &
plain=$!
nice -n 12 python3 -I -O -B "$v" > "$tmp/opt" &
opt=$!
nice -n 12 python3 -I -B -W error "$v" > "$tmp/warn" &
warn=$!
failed=0
for child in "$plain" "$opt" "$warn"; do
    wait "$child" || failed=1
done
test "$failed" -eq 0
cmp "$tmp/plain" "$tmp/opt"
cmp "$tmp/plain" "$tmp/warn"
{
 echo "python3 -I -B $v | exit 0"
 echo "python3 -I -O -B $v | exit 0"
 echo "python3 -I -B -W error $v | exit 0"
 (cd "$tmp" && sha256sum plain opt warn)
 echo "cmp plain opt | cmp plain warn | exit 0"
 echo "R4 PASS 3/3 | byte-identical | $(wc -c < "$tmp/plain") bytes each"
} >> "$tmp/receipt"
mv "$tmp/plain" verify_stdout.txt
mv "$tmp/receipt" verify_receipt.txt
cat verify_receipt.txt
