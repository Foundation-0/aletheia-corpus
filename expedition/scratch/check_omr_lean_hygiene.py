#!/usr/bin/env python3
"""Check cooper row in open-math-results README and inspect gh search code hits for native_decide/sorry."""
import json
from pathlib import Path

readme_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/94/output.txt")
for i, line in enumerate(readme_path.read_text(encoding="utf-8").splitlines(), 1):
    if "cooper" in line.lower() or "Summary of Results" in line or "Lean 4 Formalizations" in line:
        print(f"README L{i}: {line}")

nd_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/136/output.txt")
nd_text = nd_path.read_text(encoding="utf-8")
nd_data = json.loads(nd_text[nd_text.index("["):])
print(f"\nnative_decide search hits: {len(nd_data)}")
for item in nd_data:
    if item["path"].endswith(".lean"):
        print("  LEAN HIT:", item["path"])
        for m in item["textMatches"]:
            print("   ", m["fragment"].replace("\n", " ")[:180])
