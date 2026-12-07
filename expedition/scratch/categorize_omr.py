#!/usr/bin/env python3
"""Categorize all 385 targets in open-math-results and cross-check against open-conjectures slugs."""
import json
from collections import Counter, defaultdict
from pathlib import Path

raw_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/41/output.txt")
text = raw_path.read_text(encoding="utf-8")
data = json.loads(text[text.index("["):])

target_files = defaultdict(set)
for item in data:
    p = item["path"]
    if p.startswith("targets/") and item["type"] == "blob":
        parts = p.split("/")
        if len(parts) >= 3:
            target_files[parts[1]].add(parts[2])

cats = Counter()
for t in target_files:
    if t.startswith("oeis-"):
        cats["oeis"] += 1
    elif any(t.startswith(p) for p in ("algebraic-", "algorithmic-", "communication-", "magnification-", "non-relativizing-", "proof-complexity-", "rigidity-tensors-")):
        cats["open-conjectures-slug"] += 1
    else:
        cats["paper/preprint"] += 1

open_conj_slugs = [
    t for t in sorted(target_files)
    if any(t.startswith(p) for p in ("algebraic-", "algorithmic-", "communication-", "magnification-", "non-relativizing-", "proof-complexity-", "rigidity-tensors-"))
]

# Also parse README summary table verdicts
readme_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/94/output.txt")
verdicts = Counter()
lean_count_readme = 0
for line in readme_path.read_text(encoding="utf-8").splitlines():
    if line.startswith("| ") and "[`targets/" in line or ("|" in line and "targets/" in line and line.startswith("| ")):
        cols = [c.strip() for c in line.split("|")[1:-1]]
        if len(cols) >= 6:
            verdicts[cols[3]] += 1
            if cols[5] != "—":
                lean_count_readme += 1

print("Target categories:", dict(cats))
print("Open-conjectures slugs in open-math-results:", open_conj_slugs)
print("README table verdict counts:", dict(verdicts))
print("README Lean column non-dash count:", lean_count_readme)
