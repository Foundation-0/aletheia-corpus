#!/usr/bin/env python3
"""Build model-neutral RO snapshot for sparse_matching_cayley_gpu_audit."""
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

HOME = Path.home()
SRC = HOME / "Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley"
SNAP = HOME / ".cache/aletheia-snaps/sparse_matching_cayley_gpu_audit"
VERDICT = HOME / ".cache/aletheia-snaps/sparse_matching_cayley_gpu_audit_verdict.md"
BRIEF = SRC / "BRIEF_AUDIT_ASTRA83.md"

LEAK_SNAP_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-dec|sop-\d+|aletheia|/home/|prereg-|audit_log)",
    re.IGNORECASE,
)
LEAK_BRIEF_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-dec|sop-\d+|prereg-|audit_log)",
    re.IGNORECASE,
)


def make_writable(path: Path) -> None:
    if not path.exists():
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
            mode = p.stat().st_mode
            os.chmod(p, mode & ~0o222)
        for d in dirs:
            p = Path(root) / d
            mode = p.stat().st_mode
            os.chmod(p, mode & ~0o222)
    mode = path.stat().st_mode
    os.chmod(path, mode & ~0o222)


def main() -> int:
    if SNAP.exists():
        make_writable(SNAP)
        shutil.rmtree(SNAP)
    if VERDICT.exists():
        VERDICT.unlink()
    SNAP.mkdir(parents=True, exist_ok=True)

    sha_lines = (SRC / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    copied = 0
    for line in sha_lines:
        parts = line.strip().split()
        if len(parts) < 2:
            continue
        fname = parts[1]
        dst_name = "STUDY_GPU_REPORT.md" if fname == "ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md" else fname
        shutil.copy2(SRC / fname, SNAP / dst_name)
        copied += 1

    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["LC_ALL"] = "C"

    for args in (["run_r4.py", "--write", "--jobs", "2"], ["run_r4.py", "--check", "--jobs", "2"]):
        res = subprocess.run(
            [sys.executable, "-I", "-B", *args],
            cwd=str(SNAP),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            print(f"FAIL {' '.join(args)}: rc={res.returncode}")
            print(res.stdout[-800:])
            print(res.stderr[-800:])
            return 2

    sha_res = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"],
        cwd=str(SNAP),
        capture_output=True,
        text=True,
        check=False,
    )
    if sha_res.returncode != 0:
        print("SHA FAIL:", sha_res.stdout[-400:], sha_res.stderr[-400:])
        return 3
    sha_ok = sum(1 for ln in sha_res.stdout.splitlines() if ln.endswith(": OK"))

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
    brief_txt = BRIEF.read_text(encoding="utf-8")
    for m in LEAK_BRIEF_RE.finditer(brief_txt):
        leaks.append(f"BRIEF:{m.group(0)}")
        if len(leaks) >= 20:
            break

    if leaks or pycache:
        print(f"BLIND_LEAKS={len(leaks)} PYCACHE={len(pycache)}")
        for lk in leaks[:10]:
            print("  LEAK:", lk)
        return 4

    make_readonly(SNAP)
    print(f"SNAP_OK copied={copied} sha_ok={sha_ok} PYCACHE=0 BLIND_LEAKS=0 path={SNAP}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
