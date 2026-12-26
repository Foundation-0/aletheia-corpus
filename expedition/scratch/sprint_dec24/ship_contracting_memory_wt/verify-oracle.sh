#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
out="$1"
mkdir -p "$out"
python3 -I -B - <<'PY'
import ast
from pathlib import Path

tree = ast.parse(Path("oracle.py").read_text())
violations = [
    node.lineno for node in ast.walk(tree)
    if isinstance(node, ast.Assert)
    or (isinstance(node, ast.Constant) and isinstance(node.value, float))
    or (isinstance(node, ast.Name) and node.id == "float")
]
if violations:
    raise SystemExit(f"Assertion or float at lines {violations}")
print("No bare assertions, float literals or float calls")
for node in sorted(ast.walk(tree), key=lambda node: getattr(node, "lineno", 0)):
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        print(f"Division at line {node.lineno}: {ast.unparse(node)}")
PY
for mode in ordinary optimised strict; do
    case "$mode" in
        ordinary) flags=(-I -B) ;;
        optimised) flags=(-I -O -B) ;;
        strict) flags=(-I -B -W error) ;;
    esac
    python3 "${flags[@]}" oracle.py "$out/$mode.json" | tee "$out/$mode.log"
done
cmp "$out/ordinary.json" "$out/optimised.json"
cmp "$out/ordinary.json" "$out/strict.json"
sha256sum "$out/ordinary.json"
if [[ "${2:-}" == mutation ]]; then
    python3 -I -B - "$out" <<'PY'
from pathlib import Path
import re
import subprocess
import sys
import tempfile

source = Path("oracle.py").read_text()
old = "    out = [span]"
if source.count(old) != 1:
    raise SystemExit("Mutation site is ambiguous")
out = Path(sys.argv[1])
with tempfile.TemporaryDirectory(dir=out) as temporary:
    script = Path(temporary) / "mutation.py"
    script.write_text(source.replace(old, "    out = [span + 1]"))
    certificate = script.with_suffix(".json")
    result = subprocess.run(
        [sys.executable, "-I", "-O", "-B", str(script), str(certificate)],
        capture_output=True, text=True,
    )
    (out / "mutation.log").write_text(result.stdout + result.stderr)
    match = re.search(r"RuntimeError: check [0-9]+ of group .* failed", result.stderr)
    if result.returncode != 1 or match is None or certificate.exists():
        raise SystemExit("Mutation did not fail at an oracle check")
    print(match[0])
PY
fi
if find . -path './.lake' -prune -o -name __pycache__ -print | rg .; then exit 1; fi
