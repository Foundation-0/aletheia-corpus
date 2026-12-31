#!/usr/bin/env python3
"""Build a model-neutral read-only audit snapshot for the quant/RL/SSM study."""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

SRC = Path(os.environ["HOME"]) / "Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/astra85_nvidia_quant_rl_ssm"
BRIEF = Path(os.environ["HOME"]) / "Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/BRIEF_AUDIT_ASTRA85.md"
SNAP_ROOT = Path(os.environ["HOME"]) / ".cache/aletheia-snaps"
SNAP = SNAP_ROOT / "nvidia_quant_rl_ssm_audit"

IMMUTABLE_FILES = [
    "DESIGN.md",
    "MANUSCRIPT.md",
    "STUDY_REPORT.md",
    "assemble.py",
    "exact.py",
    "gpu_results.json",
    "gpu_validate_nvidia_convergence.py",
    "nvidia_convergence_certificates.json",
    "report.py",
]

LEAK_RE_I = re.compile(
    r"\b(?:codex|astra|opus|claude|gpt[-_ ]?[0-9]|gemini|mistral|vibe[-_ ]?swarm|"
    r"antigravity|lpi[-_ ]?[0-9]+|sop[-_ ]?[0-9]+|exp[-_ ]?lpi[0-9]+)\b|/home/[a-zA-Z0-9._-]+/",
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
    expected_map = {rel: expected_hex for expected_hex, rel in entries}
    for expected_hex, rel in entries:
        src_file = SRC / rel
        dst_file = SNAP / rel
        shutil.copy2(src_file, dst_file)
        if sha256(dst_file) != expected_hex:
            print(f"SRC_SHA_MISMATCH {rel}", file=sys.stderr)
            return 2
    shutil.copy2(manifest, SNAP / "SHA256SUMS.txt")
    print(f"SRC_SHA_CHECK_OK lines={len(entries)}")

    # Redact ONLY the 3 blinding-leak literals in verification scripts (leaving all 9 scientific/prose/GPU files byte-identical)
    r4_p = SNAP / "run_r4.py"
    r4_p.write_text(r4_p.read_text(encoding="utf-8").replace('"ASTRA85_RECEIPT.md"', '"VERIFICATION_RECEIPT.md"'), encoding="utf-8")

    mut_p = SNAP / "mutate_nvidia_convergence.py"
    mut_p.write_text(mut_p.read_text(encoding="utf-8").replace('"ASTRA-85"', '"INTERNAL-99"'), encoding="utf-8")

    ver_p = SNAP / "verify_nvidia_convergence.py"
    ver_p.write_text(
        ver_p.read_text(encoding="utf-8").replace("astra|lpi[-_ ]?446", "internal[-_ ]?[0-9]+|track[-_ ]?[0-9]+"),
        encoding="utf-8",
    )

    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    for mode in ("--write", "--check"):
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "run_r4.py", mode, "--jobs", "2"],
            cwd=str(SNAP),
            env=env,
            capture_output=True,
            text=True,
        )
        print(f"RUN_R4_{mode.lstrip('-').upper()}_RC={proc.returncode}")
        for line in proc.stdout.strip().splitlines()[-3:]:
            print("  " + line[:160])
        if proc.returncode != 0:
            print(proc.stderr[:400], file=sys.stderr)
            return 3

    # Verify all 9 immutable science/prose/data/GPU files stayed 100% byte-identical
    for rel in IMMUTABLE_FILES:
        if sha256(SNAP / rel) != expected_map[rel]:
            print(f"IMMUTABLE_DRIFT {rel}", file=sys.stderr)
            return 4
    print(f"IMMUTABLE_9_OK")

    # Strict 0-exemption blind leak scan across ALL snapshot files + audit brief
    leaks = []
    for p in sorted(SNAP.iterdir()):
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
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

    # Make snapshot read-only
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
