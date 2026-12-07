#!/usr/bin/env python3
"""Summarize open-math-results targets, file types (PROOF/COUNTEREXAMPLE/AUDIT/CONTESTED/verify.py), and lean/ files."""
import json
from collections import defaultdict
from pathlib import Path

raw_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/41/output.txt")
text = raw_path.read_text(encoding="utf-8")
data = json.loads(text[text.index("["):])

target_files = defaultdict(set)
lean_files = []
for item in data:
    p = item["path"]
    if p.startswith("targets/") and item["type"] == "blob":
        parts = p.split("/")
        if len(parts) >= 3:
            target_files[parts[1]].add(parts[2])
    elif p.startswith("lean/") and item["type"] == "blob":
        lean_files.append((p, item.get("size", 0)))

counts = defaultdict(int)
contested = []
for t, files in sorted(target_files.items()):
    if "PROOF.md" in files:
        counts["PROOF.md"] += 1
    if "COUNTEREXAMPLE.md" in files:
        counts["COUNTEREXAMPLE.md"] += 1
    if "AUDIT.md" in files:
        counts["AUDIT.md"] += 1
    if "CONTESTED.md" in files:
        counts["CONTESTED.md"] += 1
        contested.append(t)
    if "verify.py" in files:
        counts["verify.py"] += 1
    if any(f.endswith(".lean") for f in files):
        counts["target_lean"] += 1

print(f"Targets total: {len(target_files)}")
print("Artifact counts across targets:", dict(counts))
print("Contested targets:", contested)
print(f"\nLean files ({len(lean_files)}):")
for p, sz in sorted(lean_files):
    print(f"  {p} ({sz} B)")
