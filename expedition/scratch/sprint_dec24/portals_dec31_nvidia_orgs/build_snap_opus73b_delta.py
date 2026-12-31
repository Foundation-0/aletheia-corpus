#!/usr/bin/env python3
"""Build a model-neutral read-only delta audit snapshot for the repaired Spin(3)/chirality/F2 homology study."""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

SRC = Path(os.environ["HOME"]) / "Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology"
BRIEF = Path(os.environ["HOME"]) / "Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/BRIEF_AUDIT_DELTA_OPUS73B.md"
SNAP_ROOT = Path(os.environ["HOME"]) / ".cache/aletheia-snaps"
SNAP = SNAP_ROOT / "spin3_homology_delta_audit"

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
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)

    # Copy exact files listed in SHA256SUMS.txt + SHA256SUMS.txt itself
    sums_path = SRC / "SHA256SUMS.txt"
    if not sums_path.exists():
        raise SystemExit("Missing SHA256SUMS.txt in SRC")
    files = ["SHA256SUMS.txt"]
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        _, fname = line.split(None, 1)
        files.append(fname.strip())

    for fname in files:
        src_f = SRC / fname
        dst_f = SNAP / fname
        shutil.copy2(src_f, dst_f)
        if sha256(src_f) != sha256(dst_f):
            raise SystemExit(f"Copy SHA mismatch for {fname}")

    # Verify sha256sum -c inside snapshot
    proc = subprocess.run(["sha256sum", "-c", "SHA256SUMS.txt"], cwd=SNAP, capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(f"sha256sum -c failed in SNAP:\n{proc.stdout}\n{proc.stderr}")

    # Blindness leak check across snapshot files and prompt brief
    leaks: list[str] = []
    for p in list(SNAP.rglob("*")) + [BRIEF]:
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        for m in LEAK_RE_I.finditer(text):
            leaks.append(f"{p.name}: {m.group(0)}")
        for m in LEAK_RE_S.finditer(text):
            leaks.append(f"{p.name}: {m.group(0)}")

    if leaks:
        print("BLIND_LEAKS_FOUND:", file=sys.stderr)
        for item in leaks[:30]:
            print(" ", item, file=sys.stderr)
        return 2

    # Make snapshot read-only
    for root, dirs, fnames in os.walk(SNAP, topdown=False):
        for name in fnames:
            os.chmod(Path(root) / name, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
        for name in dirs:
            os.chmod(Path(root) / name, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP)
    os.chmod(SNAP, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP)

    print(f"SNAP_OPUS73B_DELTA_OK files={len(files)} BLIND_LEAKS=0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
