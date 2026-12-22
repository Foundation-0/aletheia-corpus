#!/usr/bin/env python3
"""Extract Verge audit text from Claude stream-json log."""
import json
from pathlib import Path

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56")
lp = base / "audit_verge_dag.jsonl"
text = ""
chunks = []
for line in lp.read_text(encoding="utf-8", errors="replace").splitlines():
    s = line.strip()
    if not s.startswith("{"):
        continue
    try:
        o = json.loads(s)
    except json.JSONDecodeError:
        continue
    if o.get("type") == "result" and o.get("result"):
        text = str(o["result"])
    elif o.get("type") == "assistant":
        for b in (o.get("message", {}) or {}).get("content", []) or []:
            if isinstance(b, dict) and b.get("type") == "text":
                chunks.append(str(b.get("text", "")))
final = text or "\n".join(chunks)
out = base / "AUDIT_VERGE_DAG_OPUS56.md"
out.write_text(final.rstrip() + "\n", encoding="utf-8")
print(f"WROTE {out} ({len(final.splitlines())} lines)")
