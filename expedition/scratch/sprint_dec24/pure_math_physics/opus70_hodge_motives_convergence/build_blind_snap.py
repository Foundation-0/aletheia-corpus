#!/usr/bin/env python3
"""Build a model-neutral RO audit snapshot for the Hodge theory & motives bridge study."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path(__file__).resolve().parent
SNAP = Path.home() / ".cache" / "aletheia-snaps" / "hodge_motives_bridge_audit"

COPY_MAP = {
    "MANUSCRIPT.md": "MANUSCRIPT.md",
    "OPUS70_HODGE_MOTIVES_REPORT.md": "STUDY_REPORT.md",
    "verify_hodge_motives_bridge.py": "verify_hodge_motives_bridge.py",
    "mutate_hodge_motives_bridge.py": "mutate_hodge_motives_bridge.py",
    "run_r4.py": "run_r4.py",
}

def main() -> int:
    if SNAP.exists():
        for root, dirs, files in os.walk(SNAP):
            os.chmod(root, 0o755)
            for name in dirs:
                os.chmod(os.path.join(root, name), 0o755)
            for name in files:
                os.chmod(os.path.join(root, name), 0o644)
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)

    for src_name, dst_name in COPY_MAP.items():
        data = (SRC / src_name).read_text(encoding="utf-8")
        data = data.replace("OPUS70_HODGE_MOTIVES_REPORT.md", "STUDY_REPORT.md")
        data = re.sub(r"\bLPI-441\b", "Study", data)
        data = re.sub(r"\bOPUS[-_]?70\b", "Study", data, flags=re.IGNORECASE)
        (SNAP / dst_name).write_text(data, encoding="utf-8")

    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    for flag in ("--write", "--check"):
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "run_r4.py", flag, "--jobs", "4"],
            cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
        )
        print(f"RUN_R4_{flag[2:].upper()}_RC={proc.returncode} {proc.stdout.strip()} {proc.stderr.strip()}")
        if proc.returncode != 0:
            return proc.returncode

    proc = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"],
        cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
    )
    ok_count = sum(1 for line in proc.stdout.splitlines() if line.endswith(": OK"))
    print(f"SHA_CHECK_RC={proc.returncode} ok={ok_count}")
    return proc.returncode

if __name__ == "__main__":
    raise SystemExit(main())
