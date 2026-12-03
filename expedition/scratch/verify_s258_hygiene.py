#!/usr/bin/env python3
"""Full recursive os.walk hygiene check on track-s258-silicon-conductive-medium/ and ledger SHAs."""
import hashlib
import os
from pathlib import Path

TRACK = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium")
BAD_EXTS = {".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pt", ".pth", ".bin", ".safetensors", ".so", ".o", ".a", ".gguf"}

files_checked = 0
bad_ext = []
elf_files = []
crlf_files = []
pycache_dirs = []
symlinks = []

for root, dirs, files in os.walk(TRACK):
    for d in dirs:
        if d == "__pycache__":
            pycache_dirs.append(os.path.join(root, d))
    for fn in files:
        fp = Path(root) / fn
        files_checked += 1
        if fp.is_symlink():
            symlinks.append(str(fp))
            continue
        if fp.suffix.lower() in BAD_EXTS:
            bad_ext.append(str(fp))
        data = fp.read_bytes()
        if data.startswith(b"\x7fELF"):
            elf_files.append(str(fp))
        if b"\r" in data:
            crlf_files.append(str(fp))

print(f"files_checked={files_checked}")
print(f"pycache_dirs={len(pycache_dirs)} bad_ext={len(bad_ext)} elf={len(elf_files)} crlf={len(crlf_files)} symlinks={len(symlinks)}")
if pycache_dirs or bad_ext or elf_files or crlf_files or symlinks:
    print("HYGIENE_FAIL", pycache_dirs, bad_ext, elf_files, crlf_files, symlinks)
    raise SystemExit(1)
print("HYGIENE_PASS")

print("\n=== FINAL RECEIPT SHA-256 ===")
TARGETS = [
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/S258_Q126_ARM1_R2_BLIND_AUDIT_SUMMARY.md"),
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s258-silicon-conductive-medium/STAGE1_SUMMARY.md"),
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md"),
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md"),
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md"),
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/COMMENT_SILISENSE_19.md"),
    Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/COMMENT_OPTIFAB_28.md"),
]
for p in TARGETS:
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    print(f"{h}  {p.name}")
