#!/usr/bin/env python3
"""Parse saved open-math-results GitHub tree JSON to enumerate all targets and cooper artifacts."""
import json
from pathlib import Path

raw_path = Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/eea25dd2-d7fd-47b5-b72f-e96f1f8d8290/.system_generated/steps/41/output.txt")
text = raw_path.read_text(encoding="utf-8")
start = text.index("[")
data = json.loads(text[start:])

targets = sorted({
    item["path"].split("/")[1]
    for item in data
    if item["path"].startswith("targets/") and item["path"].count("/") >= 1
})
cooper_files = [
    (item["path"], item["type"], item.get("size"))
    for item in data
    if "cooper" in item["path"].lower()
]
lean_files = [
    (item["path"], item.get("size"))
    for item in data
    if item["path"].startswith("lean/") and item["type"] == "blob"
]
root_files = [
    (item["path"], item["type"], item.get("size"))
    for item in data
    if "/" not in item["path"]
]

print(f"Total tree items: {len(data)}")
print(f"Total targets/: {len(targets)}")
print(f"Total lean/ blobs: {len(lean_files)}")
print("Root items:", root_files)
print("\nCooper matches:")
for p in cooper_files:
    print(" ", p)
print("\nAll targets:")
for i, t in enumerate(targets, 1):
    print(f"  {i:3d}. {t}")
