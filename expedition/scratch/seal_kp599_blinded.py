#!/usr/bin/env python3
"""Seal a zero-leak read-only blinded snapshot for Kneser-Poulsen #599."""
import hashlib
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path

SRC = Path.home() / "Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus58_kneser_poulsen_599"
SNAP = Path.home() / ".cache/aletheia-snaps/kp599_kneser_poulsen_blinded_r1"

TEXT_FILES = {
    "OPUS58_KNESER_POULSEN_599_REPORT.md": "KNESER_POULSEN_599_REPORT.md",
    "PRIOR_ART_KP599.md": "PRIOR_ART_KP599.md",
    "CLAIMS_SPEC.md": "CLAIMS_SPEC.md",
    "verify_kp599.py": "verify_kp599.py",
    "independent_recheck.py": "independent_recheck.py",
    "mutate_kp599.py": "mutate_kp599.py",
    "run_r4.py": "run_r4.py",
}

BINARY_DIRS = ["prior_art_sources"]

REPLACEMENTS = [
    ("OPUS58_KNESER_POULSEN_599_REPORT.md", "KNESER_POULSEN_599_REPORT.md"),
    ("OPUS58 / Kneser", "KP599 / Kneser"),
    ("OPUS58 — Kneser", "KP599 — Kneser"),
    ("OPUS58 release", "KP599 release"),
    ("OPUS58 exact verifier", "KP599 exact verifier"),
    ("OPUS58", "KP599"),
    ("opus58", "kp599"),
]

LEAK_RE = re.compile(
    r"(opus|claude|astra|codex|gemini|anthropic|openai|mistral|vibe|shahid|/home/|LPI-|SOP-|CS-|AUDIT-)",
    re.IGNORECASE,
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def chmod_tree_rw(root: Path) -> None:
    if not root.exists():
        return
    for dirpath, dirnames, filenames in os.walk(root):
        os.chmod(dirpath, stat.S_IRWXU)
        for name in filenames:
            p = Path(dirpath) / name
            os.chmod(p, stat.S_IRUSR | stat.S_IWUSR)


def chmod_tree_ro(root: Path) -> None:
    for dirpath, dirnames, filenames in os.walk(root, topdown=False):
        for name in filenames:
            p = Path(dirpath) / name
            mode = p.stat().st_mode
            os.chmod(p, mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))
        mode = Path(dirpath).stat().st_mode
        os.chmod(dirpath, mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))


def main() -> int:
    if SNAP.exists():
        chmod_tree_rw(SNAP)
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)

    for src_name, dst_name in TEXT_FILES.items():
        text = (SRC / src_name).read_text(encoding="utf-8")
        for old, new in REPLACEMENTS:
            text = text.replace(old, new)
        (SNAP / dst_name).write_text(text, encoding="utf-8")

    for dname in BINARY_DIRS:
        shutil.copytree(SRC / dname, SNAP / dname)

    # Scan all text files for leaks before running R4
    leaks = []
    for p in sorted(SNAP.rglob("*")):
        if p.is_file() and p.suffix in {".md", ".py", ".txt", ".json"}:
            for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
                if LEAK_RE.search(line):
                    leaks.append(f"{p.relative_to(SNAP)}:{lineno}:{line[:120]}")
    if leaks:
        print("SNAP_LEAK_SCAN_FAIL:", len(leaks))
        for item in leaks[:20]:
            print("  ", item)
        return 2

    # Run 3x R4 parity via run_r4.py inside snapshot
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = ""
    res = subprocess.run(
        [sys.executable, "-I", "-B", "run_r4.py"],
        cwd=str(SNAP),
        env=env,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print("R4_FAIL rc=", res.returncode)
        print(res.stdout[-500:])
        print(res.stderr[-500:])
        return 3
    print("R4_OK:", res.stdout.strip().splitlines()[-1] if res.stdout.strip() else "empty")

    # Remove any __pycache__ if somehow created
    for pc in list(SNAP.rglob("__pycache__")):
        shutil.rmtree(pc)

    # Re-scan after R4 (including R4.json and R4_logs)
    leaks_after = []
    for p in sorted(SNAP.rglob("*")):
        if p.is_file() and (p.suffix in {".md", ".py", ".txt", ".json", ".out", ".err"}):
            text = p.read_text(encoding="utf-8", errors="replace")
            for lineno, line in enumerate(text.splitlines(), 1):
                if LEAK_RE.search(line):
                    leaks_after.append(f"{p.relative_to(SNAP)}:{lineno}:{line[:120]}")
    if leaks_after:
        print("SNAP_LEAK_SCAN_POST_R4_FAIL:", len(leaks_after))
        for item in leaks_after[:20]:
            print("  ", item)
        return 4
    print("SNAP_LEAK_SCAN=0")

    # Generate SHA256SUMS
    entries = []
    for p in sorted(SNAP.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS":
            rel = p.relative_to(SNAP).as_posix()
            entries.append(f"{sha256_file(p)}  {rel}")
    (SNAP / "SHA256SUMS").write_text("\n".join(entries) + "\n", encoding="utf-8")

    chk = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=str(SNAP), capture_output=True, text=True)
    if chk.returncode != 0:
        print("SHA256SUMS_FAIL:", chk.stderr[:300])
        return 5
    print(f"SHA256SUMS_OK: {len(entries)}/{len(entries)}")

    chmod_tree_ro(SNAP)
    print(f"SEALED_RO: {SNAP}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
