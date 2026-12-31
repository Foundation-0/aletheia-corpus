#!/usr/bin/env python3
"""Build model-neutral RO snapshot for erdos36_min_overlap_audit."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path(__file__).resolve().parent
SNAP = Path.home() / ".cache" / "aletheia-snaps" / "erdos36_min_overlap_audit"
VERDICT = Path.home() / ".cache" / "aletheia-snaps" / "erdos36_min_overlap_audit_verdict.md"
BRIEF = SRC / "BRIEF_AUDIT_OPUS71_ERDOS36.md"

LEAK_SNAP_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-\w*\d|sop-\d+|aletheia|/home/|prereg-|audit_log)",
    re.IGNORECASE,
)
LEAK_BRIEF_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-\w*\d|sop-\d+|prereg-|audit_log)",
    re.IGNORECASE,
)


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
    for root, dirs, files in os.walk(path, topdown=False):
        for f in files:
            p = Path(root) / f
            os.chmod(p, p.stat().st_mode & ~0o222)
        for d in dirs:
            p = Path(root) / d
            os.chmod(p, p.stat().st_mode & ~0o222)
    os.chmod(path, path.stat().st_mode & ~0o222)


def main() -> int:
    if SNAP.exists():
        make_writable(SNAP)
        shutil.rmtree(SNAP)
    if VERDICT.exists():
        make_writable(VERDICT)
        VERDICT.unlink()
    SNAP.mkdir(parents=True, exist_ok=True)

    sha_lines = (SRC / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    copied = 0
    for line in sha_lines:
        parts = line.strip().split()
        if len(parts) < 2:
            continue
        fname = parts[1]
        if fname in ("R4_RECEIPT.json",):
            continue
        dst_name = "STUDY_REPORT.md" if fname == "OPUS71_ERDOS36_REPORT.md" else fname
        shutil.copy2(SRC / fname, SNAP / dst_name)
        copied += 1

    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    for flag in ("--write", "--check"):
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "run_r4.py", flag, "--jobs", "2"],
            cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
        )
        print(f"RUN_R4_{flag[2:].upper()}_RC={proc.returncode} {proc.stdout.strip()} {proc.stderr.strip()}")
        if proc.returncode != 0:
            return proc.returncode

    sha_proc = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"],
        cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
    )
    ok_count = sum(1 for ln in sha_proc.stdout.splitlines() if ln.endswith(": OK"))
    if sha_proc.returncode != 0 or ok_count != 7:
        print(f"SHA_FAIL rc={sha_proc.returncode} ok={ok_count}")
        return 3

    pycache = list(SNAP.rglob("__pycache__")) + list(SNAP.rglob("*.pyc"))
    leaks = []
    for p in sorted(SNAP.rglob("*")):
        if not p.is_file():
            continue
        if LEAK_SNAP_RE.search(p.name):
            leaks.append(f"FNAME:{p.name}")
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for m in LEAK_SNAP_RE.finditer(txt):
            leaks.append(f"{p.name}:{m.group(0)}")
            if len(leaks) >= 15:
                break
    for m in LEAK_BRIEF_RE.finditer(BRIEF.read_text(encoding="utf-8")):
        leaks.append(f"BRIEF:{m.group(0)}")
        if len(leaks) >= 20:
            break

    if leaks or pycache:
        print(f"BLIND_LEAKS={len(leaks)} PYCACHE={len(pycache)}")
        for lk in leaks[:12]:
            print("  LEAK:", lk)
        return 4

    make_readonly(SNAP)
    print(f"SNAP71_OK copied={copied} sha_ok={ok_count} PYCACHE=0 BLIND_LEAKS=0 path={SNAP}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
