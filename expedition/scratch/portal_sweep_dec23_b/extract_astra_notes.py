#!/usr/bin/env python3
"""Extract Astra agent_message and reasoning highlights from mlc_astra_whypeel.log."""
import json
from pathlib import Path

log_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/mlc_astra_whypeel.log")
out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/ASTRA_DRAFT_NOTES.md")

notes = []
with log_path.open("r", encoding="utf-8", errors="replace") as f:
    for line in f:
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "item.completed":
            item = obj.get("item", {})
            itype = item.get("type", "")
            text = item.get("text", "")
            if itype in ("agent_message", "reasoning") and text:
                notes.append((itype, text.strip()))

lines = ["# Extracted Astra 6.3 Prior Audit Notes (from interrupted 21m run)\n"]
lines.append(f"Total reasoning/message blocks extracted: {len(notes)}\n")
for idx, (itype, text) in enumerate(notes, 1):
    # Keep full text of agent_message and concise tail/chunks of reasoning
    lines.append(f"\n## Block {idx} ({itype})\n")
    lines.append(text + "\n")

out_path.write_text("\n".join(lines), encoding="utf-8")
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes, {len(notes)} blocks)")
