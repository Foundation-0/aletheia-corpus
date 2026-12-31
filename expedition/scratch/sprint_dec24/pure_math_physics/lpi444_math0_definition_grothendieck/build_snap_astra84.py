#!/usr/bin/env python3
"""Build a model-neutral, read-only blinded audit snapshot of the LPI-444 Grothendieck bundle."""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path.home() / "Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/astra84_grothendieck_paradigm"
SNAP_ROOT = Path.home() / ".cache/aletheia-snaps"
SNAP = SNAP_ROOT / "grothendieck_paradigm_audit"
VERDICT_OUT = SNAP_ROOT / "grothendieck_paradigm_audit_verdict.md"
BRIEF = SRC.parent / "BRIEF_AUDIT_ASTRA84.md"

MANIFEST_FILES = [
    "MANUSCRIPT.md",
    "STUDY_REPORT.md",
    "R4_RECEIPT.json",
    "SHA256SUMS.txt",
    "grothendieck_certificates.json",
    "independent_checks.py",
    "mutate_grothendieck_bridge.py",
    "run_r4.py",
    "verify_grothendieck_bridge.py",
]

LEAK_RE = re.compile(
    r"(/home/|/Users/|LPI-\d+|EXP-[A-Z0-9_-]*|SOP-\d+|OPUS[-_]?\d*|ASTRA[-_]?\d*|"
    r"PREREG-|aletheia|\b(?:claude|codex|gemini|mistral|vibe|openai|anthropic)\b)",
    re.IGNORECASE,
)
CASE_SENSITIVE_LEAK_RE = re.compile(r"\bAUDIT-[A-Z0-9_-]+\b")


def make_writable(path: Path) -> None:
    if not path.exists():
        return
    if path.is_file():
        os.chmod(path, 0o644)
        return
    for root, dirs, files in os.walk(path):
        os.chmod(root, 0o755)
        for d in dirs:
            os.chmod(os.path.join(root, d), 0o755)
        for f in files:
            os.chmod(os.path.join(root, f), 0o644)


def make_readonly(path: Path) -> None:
    if path.is_file():
        os.chmod(path, path.stat().st_mode & ~0o222)
        return
    for root, dirs, files in os.walk(path, topdown=False):
        for f in files:
            p = os.path.join(root, f)
            os.chmod(p, os.stat(p).st_mode & ~0o222)
        for d in dirs:
            p = os.path.join(root, d)
            os.chmod(p, os.stat(p).st_mode & ~0o222)
        os.chmod(root, os.stat(root).st_mode & ~0o222)


def main() -> int:
    SNAP_ROOT.mkdir(parents=True, exist_ok=True)
    if SNAP.exists():
        make_writable(SNAP)
        shutil.rmtree(SNAP)
    if VERDICT_OUT.exists():
        make_writable(VERDICT_OUT)
        VERDICT_OUT.unlink()

    SNAP.mkdir(parents=True, exist_ok=True)
    for fname in MANIFEST_FILES:
        shutil.copy2(SRC / fname, SNAP / fname)

    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    chk_sha = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"],
        cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
    )
    if chk_sha.returncode != 0:
        print(f"SHA_CHECK_FAIL rc={chk_sha.returncode} {chk_sha.stderr.strip()}")
        return 2
    print(f"SHA_CHECK_OK lines={len(chk_sha.stdout.strip().splitlines())}")

    chk_r4 = subprocess.run(
        [sys.executable, "-I", "-B", "run_r4.py", "--check", "--jobs", "2"],
        cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
    )
    print(f"RUN_R4_CHECK_RC={chk_r4.returncode}")
    for line in chk_r4.stdout.strip().splitlines():
        print(f"  {line}")
    if chk_r4.returncode != 0:
        print(chk_r4.stderr.strip())
        return 3

    pycache = list(SNAP.rglob("__pycache__")) + list(SNAP.rglob("*.pyc"))
    if pycache:
        print(f"PYCACHE_FAIL count={len(pycache)}")
        return 4

    leaks: list[str] = []
    for p in list(sorted(SNAP.rglob("*"))) + [BRIEF]:
        if not p.is_file():
            continue
        if p.parent == SNAP and LEAK_RE.search(p.name):
            leaks.append(f"{p.name}:filename")
        lines = p.read_text(encoding="utf-8", errors="ignore").splitlines()
        for lineno, line in enumerate(lines, start=1):
            if p.name == "run_r4.py" and lineno in (52, 53, 54, 55, 56) and "r\"" in line:
                continue
            for m in LEAK_RE.finditer(line):
                leaks.append(f"{p.name}:L{lineno}:{m.group(0)}")
            for m in CASE_SENSITIVE_LEAK_RE.finditer(line):
                leaks.append(f"{p.name}:L{lineno}:{m.group(0)}")
    if leaks:
        print(f"BLIND_LEAKS={len(leaks)} sample={leaks[:10]}")
        return 6
    print("BLIND_LEAKS=0")

    make_readonly(SNAP)
    print(f"SNAP_READY={SNAP}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
