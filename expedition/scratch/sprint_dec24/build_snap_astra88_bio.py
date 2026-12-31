#!/usr/bin/env python3
"""Build a clean read-only blinded snapshot of bio_chirality_avgflow_u3p for cross-family audit."""
import os
import re
import shutil
import stat
from pathlib import Path

SRC = Path.home() / "Projects/expedition/scratch/sprint_dec24/bio_chirality_avgflow_u3p"
SNAP = Path.home() / ".cache/aletheia-snaps/bio_chirality_audit"
LEAK_PAT = re.compile(
    r"(?:claude|anthropic|openai|codex|astra|gemini|mistral|opus-?\d+|lpi-\d+|sop-\d+|[REDACTED_SECRET:unix_home_path]|/Users/)",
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
    sha_lines = (SRC / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    files = [line.split()[-1] for line in sha_lines if line.strip()] + ["SHA256SUMS.txt"]
    leaks = 0
    for name in files:
        src_p = SRC / name
        dst_p = SNAP / name
        shutil.copy2(src_p, dst_p)
        text = dst_p.read_text(encoding="utf-8", errors="replace")
        if LEAK_PAT.search(text):
            leaks += 1
        os.chmod(dst_p, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
    os.chmod(SNAP, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)
    print(f"SNAP_BIO_CHIRALITY_OK files={len(files)} BLIND_LEAKS={leaks}")
    return 2 if leaks else 0

if __name__ == "__main__":
    raise SystemExit(main())
