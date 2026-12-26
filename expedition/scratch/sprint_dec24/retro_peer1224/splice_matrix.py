#!/usr/bin/env python3
"""Splice generated 74-row Section 2 matrix into PEER1224_RETRO_CORPUS_DIFF.md."""
import json, os

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224"
P = os.path.join(OUT, "PEER1224_RETRO_CORPUS_DIFF.md")
doc = json.load(open(os.path.join(OUT, "PEER1224_MECHANISMS_INVENTORY.json"), encoding="utf-8"))
B = "BUILT_AND_VERIFIED"
Q = "PARTIALLY_USED_WATERED_DOWN"
U = "COMPLETELY_UNEXTRACTED_OR_DROPPED"
SHORT = {B: "**B**", Q: "**P**", U: "**U**"}

def cell(s, n):
    s = " ".join(str(s).replace("|", "\\|").split())
    return s if len(s) <= n else s[:n - 1] + "…"

rows = [
    "| ID | Mechanism | Status | Source `file:line` (primary) | Our implementation / exact gap |",
    "|---|---|---|---|---|"
]
for m in doc["mechanisms"]:
    refs = "; ".join(m["source_refs"][:2]) if m["source_refs"] else "see JSON"
    ours = cell(m["our_implementation"], 300)
    gap = cell(m["gap_or_watering_down"], 220)
    rows.append(f"| {m['id']} | {cell(m['name'], 95)} | {SHORT[m['status']]} | `{refs}` | **Built:** {ours} **Gap:** {gap} |")

table = "\n".join(rows)
text = open(P, encoding="utf-8").read()
assert "<!-- SECTION2_MATRIX -->" in text
text = text.replace("<!-- SECTION2_MATRIX -->", table)
open(P, "w", encoding="utf-8").write(text)
print("rows:", len(doc["mechanisms"]), "md lines:", len(text.splitlines()), "bytes:", len(text.encode()))
