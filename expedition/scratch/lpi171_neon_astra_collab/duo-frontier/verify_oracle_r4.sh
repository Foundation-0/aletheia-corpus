#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B -u - <<'PY'
import ast
import hashlib
from pathlib import Path
import subprocess
import sys

oracle = Path("oracle_duo_frontier.py")
source = oracle.read_bytes()
print(sys.version)
print(hashlib.sha256(source).hexdigest(), " " + oracle.name)
tree = ast.parse(source, filename=oracle.name)
if any(isinstance(node, ast.Assert) for node in ast.walk(tree)):
    raise RuntimeError("bare assertion found in oracle")
print("PASS ZERO_BARE_ASSERTS (independent AST scan)")
baseline = None
for flags in ["-I -B", "-I -O -B", "-I -B -W error"]:
    cmd = ["python3", *flags.split(), oracle.name]
    print("$", *cmd)
    result = subprocess.run(cmd, stdout=subprocess.PIPE)
    sys.stdout.buffer.write(result.stdout)
    sys.stdout.flush()
    if result.returncode or not result.stdout.endswith(b"PASS ALL finite exact-rational checks\n"):
        raise RuntimeError(f"failed oracle run with flags {flags}, exit {result.returncode}")
    if baseline is None:
        baseline = result.stdout
    if result.stdout != baseline or source != oracle.read_bytes():
        raise RuntimeError("output or source changed between runs")
    print("PASS exit 0, output SHA-256", hashlib.sha256(result.stdout).hexdigest())
print("PASS 3/3 R4 runs, byte-identical output and unchanged source")
PY
