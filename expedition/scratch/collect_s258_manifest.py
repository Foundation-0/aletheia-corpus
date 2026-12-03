#!/usr/bin/env python3
"""Collect exact disk SHA-256 manifest for Track S258 (EXP-Q126) and verify existing SHA256SUMS."""
import hashlib
import json
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
TRACK = ROOT / "track-s258-silicon-conductive-medium"
HF_REL = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/s258-silicon-conductive-medium")
REPORTS = ROOT / "verification/reports"

def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

print("=== TRACK FILES ===")
for p in sorted(TRACK.rglob("*")):
    if p.is_file():
        rel = p.relative_to(TRACK)
        print(f"{sha(p)}  {p.stat().st_size:8d}  {rel}")

print("\n=== HF-RELEASES BINARIES & SUMS ===")
for p in sorted(HF_REL.rglob("*")):
    if p.is_file():
        rel = p.relative_to(HF_REL)
        print(f"{sha(p)}  {p.stat().st_size:8d}  {rel}")

print("\n=== VERIFY HF-RELEASES SHA256SUMS ===")
for sums_file in sorted(HF_REL.rglob("SHA256SUMS")):
    print(f"-- {sums_file.relative_to(HF_REL)} --")
    for line in sums_file.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        expected, fname = parts[0], parts[-1]
        cand = sums_file.parent / fname
        if cand.exists():
            actual = sha(cand)
            ok = "OK" if actual == expected else f"MISMATCH({actual[:16]})"
        else:
            ok = "MISSING_LOCAL"
        print(f"  {expected[:16]}  {fname}  [{ok}]")

print("\n=== BLIND AUDIT SUMMARIES ===")
for p in sorted(REPORTS.glob("S258_Q126_*")):
    print(f"{sha(p)}  {p.stat().st_size:8d}  {p.name}")
