#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=''
logs=$(realpath "$1")
for cache in __pycache__ SpinorWY/__pycache__; do
    test ! -e "$cache"
done
python3 -I -B oracle.py > "$logs/oracle-I-B.json" 2> "$logs/oracle-I-B.stderr"
python3 -I -O -B oracle.py > "$logs/oracle-I-O-B.json" 2> "$logs/oracle-I-O-B.stderr"
python3 -I -B -W error oracle.py > "$logs/oracle-I-B-W-error.json" 2> "$logs/oracle-I-B-W-error.stderr"
for mode in I-B I-O-B I-B-W-error; do
    test ! -s "$logs/oracle-$mode.stderr"
    cmp "$logs/oracle-I-B.json" "$logs/oracle-$mode.json"
done
sha256sum "$logs/oracle-I-B.json"
python3 -I -B - "$logs" <<'PY'
import ast
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

logs = Path(sys.argv[1])
script = Path("oracle.py")
source = script.read_text()
tree = ast.parse(source)
inexact_types = {"float", "complex"}
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise SystemExit(f"assert on line {node.lineno}")
    if isinstance(node, ast.Constant) and type(node.value).__name__ in inexact_types:
        raise SystemExit(f"inexact literal on line {node.lineno}")
    if isinstance(node, ast.Name) and node.id in inexact_types:
        raise SystemExit(f"inexact constructor on line {node.lineno}")


class CheckDivision(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Div):
            return ast.copy_location(ast.Call(ast.Name("_checked_division", ast.Load()), [node], []), node)
        return node


def checked_division(value):
    scope["flat"](value)
    return value


scope = {"__name__": "audit", "_checked_division": checked_division}
exec(compile(ast.fix_missing_locations(CheckDivision().visit(tree)), str(script), "exec"), scope)
with (logs / "oracle-exactness.json").open("w") as checked:
    original = sys.stdout
    try:
        sys.stdout = checked
        if scope["main"]() != 0:
            raise SystemExit("division audit failed")
    finally:
        sys.stdout = original
if (logs / "oracle-exactness.json").read_bytes() != (logs / "oracle-I-B.json").read_bytes():
    raise SystemExit("instrumented oracle differs")

canonical = "return house(u, ONE - r * ph)"
if source.count(canonical) != 1:
    raise SystemExit("mutation target is ambiguous")
with TemporaryDirectory(prefix="oracle-mutation-") as temp:
    mutant = Path(temp) / "oracle.py"
    mutant.write_text(source.replace(canonical, "return house(u, ONE + r * ph)"))
    for mode in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        result = subprocess.run([sys.executable, *mode, mutant], capture_output=True, text=True)
        if result.returncode != 1 or result.stdout or result.stderr != "FAILED: H u = r e^{i phi} u\n":
            raise SystemExit(f"unexpected mutation result: {result!r}")
if Path(temp).exists():
    raise SystemExit("mutation fixture remains")
summary = json.loads((logs / "oracle-I-B.json").read_bytes())
if summary["result"] != "pass":
    raise SystemExit("oracle result did not pass")
for seed, data in summary["seeds"].items():
    if data["checks"] != sum(f["checks"] for f in data["families"].values()):
        raise SystemExit(f"seed total mismatch: {seed}")
    if any(f["checks"] != sum(f["by_statement"].values()) for f in data["families"].values()):
        raise SystemExit(f"statement total mismatch: {seed}")
    print(f"Seed {seed}: {data['checks']} checks")
print("All modes rejected factor-sign mutation (rc=1); fixture removed")
print("Zero asserts, float/complex literals and constructors; all executed divisions exact")
PY
test -z "$(find . -path ./.lake -prune -o -name __pycache__ -print)"
