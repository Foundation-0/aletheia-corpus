#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd -- "$(dirname -- "$0")"
python3 -I -B - <<'PY'
import ast
import hashlib
import re
import subprocess
import sys
from pathlib import Path

source = Path("ShtukaClassificationAndExtBlindness.lean")
oracle = Path("verify_door10b.py")
lean = source.read_text(encoding="utf-8")
if re.findall(r"(?m)^\s*import\s+(.+)$", lean) != ["Init"]:
    raise SystemExit("Expected only import Init")
if "set_option autoImplicit false" not in lean or re.search(
        r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b|autoImplicit\s+true", lean):
    raise SystemExit("Lean source hygiene failed")
for node in ast.walk(ast.parse(oracle.read_text(encoding="utf-8"))):
    if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                                      and isinstance(node.value, (float, complex))):
        raise SystemExit("Oracle contains an assertion or inexact literal")
    if isinstance(node, ast.Import) or (isinstance(node, ast.ImportFrom)
                                        and node.module not in {"itertools", "fractions"}):
        raise SystemExit("Unexpected import")

stack, names = [], []
for line in lean.splitlines():
    if line.startswith("namespace "):
        stack.append(line.split()[1])
    if line.startswith("end ") and stack and line.split()[1] == stack[-1]:
        stack.pop()
    if line.startswith("theorem "):
        names.append(".".join(stack + [line.split()[1]]))
if not names or len(names) != len(set(names)) or names != re.findall(
        r"^#print axioms (\S+)$", lean, re.M):
    raise SystemExit("Every theorem needs one ordered dependency check")

summary = ["Door 10B verification", "Init only | autoImplicit false | CPU only"]
logs = []
for version in ("4.33.1", "4.36.0"):
    compiler = Path.home() / ".elan/toolchains" / ("leanprover--lean4---v" + version) / "bin/lean"
    if version == "4.36.0" and not compiler.exists():
        summary.append("Optional Lean 4.36.0 absent")
        continue
    banner = subprocess.check_output([compiler, "--version"]).decode().strip()
    if not banner.startswith("Lean (version " + version + ","):
        raise SystemExit("Wrong toolchain " + banner)
    proc = subprocess.run([compiler, "-DwarningAsError=true", source],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    results = proc.stdout.decode()
    if proc.returncode:
        raise SystemExit(results)
    records = re.sub(r"\n +", " ", results.strip()).splitlines()
    if len(records) != len(names):
        raise SystemExit("Unexpected compiler output length\n" + results)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    used = set()
    empty = 0
    for name, record in zip(names, records):
        if record == f"'{name}' does not depend on any axioms":
            empty += 1
            continue
        match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", record)
        if not match:
            raise SystemExit("Unexpected compiler output " + record)
        used.update(x.strip() for x in match[1].split(","))
    if used - allowed:
        raise SystemExit("Unexpected dependencies " + str(sorted(used - allowed)))
    logs.append(banner + "\n" + results)
    summary.extend([banner, f"PASS -DwarningAsError=true | {len(names)} theorems | "
                    f"{empty} axiom-free | 0 sorry | 0 custom axioms",
                    "Dependency union = " + ", ".join(sorted(used))])

summary.extend(["Complete compiler dependency output in axioms.txt",
                "Python " + sys.version.split()[0]])
runs = {}
for flags in ("-I -B", "-I -O -B", "-I -B -W error"):
    runs[flags] = subprocess.check_output([sys.executable, *flags.split(), oracle])
if len(set(runs.values())) != 1 or not runs["-I -B"]:
    raise SystemExit("R4 byte comparison failed")
summary.append(runs["-I -B"].decode("ascii").rstrip())
for flags, data in runs.items():
    summary.append(f"SHA-256 python3 {flags} = {hashlib.sha256(data).hexdigest()}")
summary.extend(["PASS R4 3/3 byte-identical stdout", "SHA-256 of replay inputs"])
for path in (source, oracle, Path("verify.sh")):
    summary.append(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path}")
log = "".join(logs)
report = "\n".join(summary) + "\n"
Path("axioms.txt").write_text(log, encoding="utf-8")
Path("VERIFICATION.txt").write_text(report, encoding="utf-8")
print(log + report, end="")
PY
