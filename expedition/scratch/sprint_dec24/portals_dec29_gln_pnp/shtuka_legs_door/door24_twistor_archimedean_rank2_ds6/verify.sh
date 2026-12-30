#!/usr/bin/env bash
# Door 24 R4 3/3 receipt: AST lint, then three independent runs compared byte for byte.
# CPU only, stdlib only, no Lean / lake.  Writes verify_stdout.txt and verify_receipt.txt.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d ./.door24-check.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
oracle=verify_door24_twistor_rank2_ds6.py

receipt() {
  echo "Door 24 R4 receipt ($(date -u +%Y-%m-%d))"
  sha256sum "$oracle"
  python3 --version
  python3 -I -B - "$oracle" <<'PY'
import ast, sys
from pathlib import Path
tree = ast.parse(Path(sys.argv[1]).read_text())
bad = []
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        bad.append("bare assert at line %d" % node.lineno)
    if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
        bad.append("inexact literal at line %d" % node.lineno)
    if isinstance(node, ast.Name) and node.id in ("float", "complex", "random", "eval", "exec"):
        bad.append("forbidden name %s at line %d" % (node.id, node.lineno))
    if isinstance(node, ast.Attribute) and node.attr in ("random", "uniform", "shuffle"):
        bad.append("forbidden attribute %s at line %d" % (node.attr, node.lineno))
    if isinstance(node, (ast.Import, ast.ImportFrom)):
        mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
        for m in mods:
            if m.split(".")[0] not in ("sys", "fractions", "math"):
                bad.append("non-stdlib-core import %s" % m)
if bad:
    raise SystemExit("AST lint failed: " + "; ".join(bad))
print("AST lint passed: zero bare asserts, zero float/complex literals, no float()/complex()/random/eval/exec, imports = sys, fractions, math")
PY
  python3 -I -B "$oracle" > "$scratch/plain"
  python3 -I -O -B "$oracle" > "$scratch/optimized"
  python3 -I -B -W error "$oracle" > "$scratch/strict"
  cmp "$scratch/plain" "$scratch/optimized"
  cmp "$scratch/plain" "$scratch/strict"
  cp "$scratch/plain" verify_stdout.txt
  grep -E '^(VERDICT|SUMMARY|RESULT):' "$scratch/plain"
  printf 'R4 3/3 byte-identical stdout (-I -B, -I -O -B, -I -B -W error), SHA-256 '
  sha256sum < "$scratch/plain" | cut -d' ' -f1
}

receipt | tee "$scratch/receipt"
cp "$scratch/receipt" verify_receipt.txt
