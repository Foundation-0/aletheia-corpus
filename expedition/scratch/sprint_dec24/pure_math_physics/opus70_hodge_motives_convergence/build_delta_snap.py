#!/usr/bin/env python3
"""Build a model-neutral RO delta audit snapshot for the Hodge theory & motives bridge study."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path(__file__).resolve().parent
SNAP_ROOT = Path.home() / ".cache" / "aletheia-snaps"
SNAP = SNAP_ROOT / "hodge_motives_bridge_delta_audit"
PRIOR_OUT = SNAP_ROOT / "hodge_motives_bridge_delta_prior_verdict.md"
REPAIR_OUT = SNAP_ROOT / "hodge_motives_bridge_delta_repair_summary.md"

COPY_MAP = {
    "MANUSCRIPT.md": "MANUSCRIPT.md",
    "OPUS70_HODGE_MOTIVES_REPORT.md": "STUDY_REPORT.md",
    "verify_hodge_motives_bridge.py": "verify_hodge_motives_bridge.py",
    "mutate_hodge_motives_bridge.py": "mutate_hodge_motives_bridge.py",
    "run_r4.py": "run_r4.py",
}


def scrub_text(text: str) -> str:
    text = text.replace("OPUS70_HODGE_MOTIVES_REPORT.md", "STUDY_REPORT.md")
    text = re.sub(r"\bLPI-[0-9]+[A-Z]?\b", "Study", text)
    text = re.sub(r"\bOPUS[-_]?[0-9]+[A-Z]?\b", "Study", text, flags=re.IGNORECASE)
    text = re.sub(r"\bASTRA[-_]?[0-9]+[A-Z]?\b", "Study", text, flags=re.IGNORECASE)
    return text


def main() -> int:
    if SNAP.exists():
        for root, dirs, files in os.walk(SNAP):
            os.chmod(root, 0o755)
            for name in dirs:
                os.chmod(os.path.join(root, name), 0o755)
            for name in files:
                os.chmod(os.path.join(root, name), 0o644)
        shutil.rmtree(SNAP)
    for aux in (PRIOR_OUT, REPAIR_OUT):
        if aux.exists():
            os.chmod(aux, 0o644)
            aux.unlink()

    SNAP.mkdir(parents=True, exist_ok=True)
    for src_name, dst_name in COPY_MAP.items():
        data = scrub_text((SRC / src_name).read_text(encoding="utf-8"))
        (SNAP / dst_name).write_text(data, encoding="utf-8")

    PRIOR_OUT.write_text(scrub_text((SRC / "AUDIT_OPUS70_VERDICT.md").read_text(encoding="utf-8")), encoding="utf-8")
    REPAIR_OUT.write_text(scrub_text((SRC / "REPAIR_OPUS70B_RECEIPT.md").read_text(encoding="utf-8")), encoding="utf-8")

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
