#!/usr/bin/env python3
"""Reusable pre-push audit: apros gate, forbidden tokens, caches, bare asserts."""
import re
import subprocess
import sys
from pathlib import Path

GATE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py"
TOKENS = [
    "/home/", "shahid", "LPI-", "SOP-", "EXP-Q", "Track A", "Track B",
    "K-06", "AUDIT-", "CS-", "Opus", "Astra", "Claude", "Codex", "Hermes",
    "Gemini", "\u2014", "WEIGHTS", "Co-Authored-By", "__pycache__",
]
RE_T1_T4 = re.compile(r"\bT[1-4]\b")
RE_8XXX = re.compile(r"#8\d{3}\b")
RE_ASSERT = re.compile(r"(?m)^\s*assert\s+")

root = Path(sys.argv[1])
files = sorted(p for p in root.rglob("*") if p.is_file())
md_files = [p for p in files if p.suffix.lower() == ".md"]
py_files = [p for p in files if p.suffix.lower() == ".py"]
extra = [Path(a) for a in sys.argv[2:]]

hits = []
for p in files + extra:
    if not p.is_file():
        continue
    try:
        text = p.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        continue
    for tok in TOKENS:
        if tok in text:
            hits.append((str(p), tok))
    for m in RE_T1_T4.finditer(text):
        hits.append((str(p), m.group(0)))
    for m in RE_8XXX.finditer(text):
        hits.append((str(p), m.group(0)))
    if p.suffix.lower() == ".py":
        for m in RE_ASSERT.finditer(text):
            hits.append((str(p), "bare assert"))
        if "require(" not in text and "ok(" not in text:
            pass

caches = [str(p) for p in files if p.suffix in (".pyc", ".pyo") or "__pycache__" in p.parts]

print("FILES", len(files))
print("FORBIDDEN_HITS", len(hits))
for h in hits:
    print("  HIT", h)
print("CACHES", len(caches))
for c in caches:
    print("  CACHE", c)
gate_targets = [str(p) for p in md_files + extra if p.suffix.lower() == ".md"]
if gate_targets:
    r = subprocess.run([sys.executable, "-I", "-B", GATE, "--dupes", "--strict"] + gate_targets,
                       capture_output=True, text=True)
    print(r.stdout.strip())
    print("GATE_EXIT", r.returncode)
    if r.returncode != 0:
        sys.exit(1)
if hits or caches:
    sys.exit(1)
print("AUDIT_PASS")
