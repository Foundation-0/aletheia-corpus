#!/usr/bin/env python3
"""Stage the binary matroidal KST study into the cloned math0 repo."""
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_matroidal_kst_f2")
REPO = Path.home() / ".cache/pr_stage/math0_binary_matroidal_kst"
STUDY = REPO / "studies/binary-matroidal-kst-k35"

FILES = [
    "verify_matroidal_kst_f2.py",
    "supplementary_checks.py",
    "README.md",
]
LEAN_FILES = [
    "lakefile.toml",
    "lean-toolchain",
    "BinaryMatroidalKst.lean",
    "Audit.lean",
]

if STUDY.exists():
    shutil.rmtree(STUDY)
STUDY.mkdir(parents=True)

for name in FILES:
    src = SRC / name
    if not src.exists():
        sys.exit(f"FAIL missing {src}")
    shutil.copy(src, STUDY / name)
    print(f"ok {name}")

for name in LEAN_FILES:
    src = SRC / "lean" / name
    if src.exists():
        shutil.copy(src, STUDY / name)
        print(f"ok {name}")
    elif name == "Audit.lean":
        print("skip Audit.lean (not produced)")
    else:
        sys.exit(f"FAIL missing {src}")

# SHA256SUMS over every staged file except itself
lines = []
for p in sorted(STUDY.rglob("*")):
    if p.is_file() and p.name != "SHA256SUMS":
        h = subprocess.run(["sha256sum", str(p)], capture_output=True, text=True, check=True).stdout.split()[0]
        lines.append(f"{h}  {p.relative_to(STUDY)}")
(STUDY / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"ok SHA256SUMS ({len(lines)} files)")
