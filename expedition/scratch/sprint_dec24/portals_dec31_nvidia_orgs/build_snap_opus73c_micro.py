#!/usr/bin/env python3
"""Build a clean read-only blinded snapshot of opus73_spin3_chirality_homology for micro-delta verification."""
import os
import re
import shutil
import stat
from pathlib import Path

SRC = Path.home() / "Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology"
SNAP = Path.home() / ".cache/aletheia-snaps/opus73c_micro_audit"
FILES = [
    "MANUSCRIPT.md",
    "STUDY_REPORT.md",
    "verify_spin3_homology.py",
    "mutate_spin3_homology.py",
    "run_r4.py",
    "spin3_chirality_homology_certificates.json",
    "R4_RECEIPT.json",
    "SHA256SUMS.txt",
]
LEAK_PAT = re.compile(
    r"(?:claude|anthropic|openai|codex|astra|gemini|mistral|opus-?73|lpi-\d+|sop-\d+|[REDACTED_SECRET:unix_home_path]|/Users/)",
    re.IGNORECASE,
)

def main() -> int:
    if SNAP.exists():
        for root, dirs, files in os.walk(SNAP):
            os.chmod(root, 0o700)
            for d in dirs:
                os.chmod(os.path.join(root, d), 0o700)
            for f in files:
                os.chmod(os.path.join(root, f), 0o600)
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)
    leaks = 0
    for name in FILES:
        src_p = SRC / name
        dst_p = SNAP / name
        shutil.copy2(src_p, dst_p)
        text = dst_p.read_text(encoding="utf-8", errors="replace")
        if LEAK_PAT.search(text):
            leaks += 1
        os.chmod(dst_p, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
    os.chmod(SNAP, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
    print(f"SNAP_OPUS73C_MICRO_OK files={len(FILES)} BLIND_LEAKS={leaks}")
    if leaks != 0:
        return 2
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
