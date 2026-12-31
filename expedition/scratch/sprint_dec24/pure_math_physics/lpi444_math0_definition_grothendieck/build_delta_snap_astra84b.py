#!/usr/bin/env python3
"""Build a model-neutral read-only delta audit snapshot for the repaired Grothendieck bundle."""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

SRC = Path(os.environ["HOME"]) / "Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/astra84_grothendieck_paradigm"
BRIEF = Path(os.environ["HOME"]) / "Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/BRIEF_AUDIT_DELTA_ASTRA84B.md"
SNAP_ROOT = Path(os.environ["HOME"]) / ".cache/aletheia-snaps"
SNAP = SNAP_ROOT / "grothendieck_delta_audit"

LEAK_RE_I = re.compile(
    r"\b(?:codex|astra|opus|claude|gpt[-_ ]?[0-9]|gemini|mistral|vibe[-_ ]?swarm|"
    r"antigravity|lpi[-_ ]?[0-9]+|sop[-_ ]?[0-9]+|exp[-_ ]?lpi[0-9]+|aletheia|openai|anthropic)\b|"
    r"/home/[a-zA-Z0-9._-]+/|/Users/[a-zA-Z0-9._-]+/",
    re.IGNORECASE,
)
LEAK_RE_S = re.compile(r"\bAUDIT-[A-Z0-9_-]+\b|\bPREREG-[A-Z0-9_-]+\b")


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    if SNAP.exists():
        for root, dirs, files in os.walk(SNAP, topdown=False):
            for name in files:
                os.chmod(Path(root) / name, stat.S_IWUSR | stat.S_IRUSR)
            for name in dirs:
                os.chmod(Path(root) / name, stat.S_IRWXU)
        os.chmod(SNAP, stat.S_IRWXU)
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)

    manifest = SRC / "SHA256SUMS.txt"
    entries = [line.strip().split(None, 1) for line in manifest.read_text(encoding="utf-8").splitlines() if line.strip()]
    shutil.copy2(manifest, SNAP / "SHA256SUMS.txt")
    for expected_hex, rel in entries:
        src_file = SRC / rel
        dst_file = SNAP / rel
        shutil.copy2(src_file, dst_file)
        if sha256(dst_file) != expected_hex:
            print(f"SHA_MISMATCH {rel}", file=sys.stderr)
            return 2
    print(f"SHA_CHECK_OK lines={len(entries)}")

    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", "run_r4.py", "--check", "--jobs", "2"],
        cwd=str(SNAP),
        env=env,
        capture_output=True,
        text=True,
    )
    print(f"RUN_R4_CHECK_RC={proc.returncode}")
    for line in proc.stdout.strip().splitlines()[-4:]:
        print("  " + line[:160])
    if proc.returncode != 0:
        print(proc.stderr[:400], file=sys.stderr)
        return 3

    leaks = []
    for p in sorted(SNAP.iterdir()):
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
            # Ignore generic clean-room regex pattern table inside run_r4.py only
            if p.name == "run_r4.py" and ("re.compile" in line or "BANNED" in line or "CLEAN_ROOM" in line or "FORBIDDEN" in line or "PATTERN" in line):
                continue
            for m in LEAK_RE_I.finditer(line):
                leaks.append(f"{p.name}:{lineno}: {m.group(0)}")
            for m in LEAK_RE_S.finditer(line):
                leaks.append(f"{p.name}:{lineno}: {m.group(0)}")
    brief_text = BRIEF.read_text(encoding="utf-8")
    for lineno, line in enumerate(brief_text.splitlines(), 1):
        for m in LEAK_RE_I.finditer(line):
            leaks.append(f"BRIEF:{lineno}: {m.group(0)}")
        for m in LEAK_RE_S.finditer(line):
            leaks.append(f"BRIEF:{lineno}: {m.group(0)}")

    print(f"BLIND_LEAKS={len(leaks)}")
    if leaks:
        for item in leaks[:20]:
            print("  LEAK:", item, file=sys.stderr)
        return 6

    for root, dirs, files in os.walk(SNAP):
        for name in files:
            os.chmod(Path(root) / name, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
        for name in dirs:
            os.chmod(Path(root) / name, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
    os.chmod(SNAP, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
    print(f"SNAP_READY={SNAP}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
