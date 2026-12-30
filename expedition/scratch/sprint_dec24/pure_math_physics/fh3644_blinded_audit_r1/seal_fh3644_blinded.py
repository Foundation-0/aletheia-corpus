#!/usr/bin/env python3
"""Seal zero-leak RO blinded snapshot for Fang-Huang #3644 cross-family audit."""
import hashlib
import os
import re
import shutil
import stat
import sys
from pathlib import Path

SRC = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra63_fang_huang_3644")
SNAP = Path.home() / ".cache" / "aletheia-snaps" / "fh3644_fang_huang_blinded_r1"

FILES = [
    ("ASTRA63_FANG_HUANG_3644_REPORT.md", "FANG_HUANG_3644_REPORT.md"),
    ("CLAIMS_SPEC.md", "CLAIMS_SPEC.md"),
    ("PRIOR_ART_FH3644.md", "PRIOR_ART_FH3644.md"),
    ("verify_fh3644.py", "verify_fh3644.py"),
    ("independent_recheck.py", "independent_recheck.py"),
    ("mutate_fh3644.py", "mutate_fh3644.py"),
    ("explore_fh3644.py", "explore_fh3644.py"),
    ("run_r4.py", "run_r4.py"),
    ("R4.json", "R4.json"),
    ("witnesses.json", "witnesses.json"),
    ("survey.json", "survey.json"),
]

SCRUB_RE = [
    (re.compile(r"\bASTRA[-_]?63\b", re.I), "AUTHOR"),
    (re.compile(r"\b(codex|openai|gpt-6\.\d[-a-z]*|claude|anthropic|opus|gemini|mistral|vibe|aletheia)\b", re.I), "EXTERNAL"),
    (re.compile(r"/home/[A-Za-z0-9_.-]+"), "<HOME>"),
]

LEAK_PAT = re.compile(
    r"([REDACTED_SECRET:unix_home_path]|ASTRA[-_]?63|OPUS[-_]?\d|LPI-\d|SOP-\d|EXP-Q|gpt-6|claude|anthropic|openai|gemini|mistral|codex|\bvibe\b)",
    re.I,
)

def make_writable(root: Path) -> None:
    if not root.exists():
        return
    for p in [root, *root.rglob("*")]:
        try:
            mode = p.stat().st_mode
            p.chmod(mode | stat.S_IWUSR | (stat.S_IXUSR if p.is_dir() else 0))
        except OSError:
            pass

def main() -> int:
    if SNAP.exists():
        make_writable(SNAP)
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)

    manifest_lines = []
    leaks = 0
    for src_name, dst_name in FILES:
        sp = SRC / src_name
        if not sp.is_file():
            print(f"MISSING_SOURCE: {sp}", file=sys.stderr)
            return 2
        text = sp.read_text(encoding="utf-8")
        if dst_name.endswith(".md"):
            text = text.replace("ASTRA63_FANG_HUANG_3644_REPORT.md", "FANG_HUANG_3644_REPORT.md")
            for pat, rep in SCRUB_RE:
                text = pat.sub(rep, text)
        dp = SNAP / dst_name
        dp.write_text(text, encoding="utf-8")
        h = hashlib.sha256(dp.read_bytes()).hexdigest()
        manifest_lines.append(f"{h}  {dst_name}\n")
        for idx, line in enumerate(text.splitlines(), 1):
            if LEAK_PAT.search(line):
                print(f"LEAK {dst_name}:{idx}: {line[:120]}", file=sys.stderr)
                leaks += 1

    (SNAP / "SHA256SUMS_BLINDED").write_text("".join(manifest_lines), encoding="utf-8")
    for p in [*SNAP.rglob("*"), SNAP]:
        mode = p.stat().st_mode
        p.chmod(mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))

    print(f"SEALED_FILES={len(FILES)} SNAP_LEAK_SCAN={leaks} SNAP={SNAP}")
    return 0 if leaks == 0 else 3

if __name__ == "__main__":
    raise SystemExit(main())
