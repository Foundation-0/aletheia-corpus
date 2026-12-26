import json
from pathlib import Path

p = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/lpi274a2_brouwer_opus56.jsonl")
out = []
for i, line in enumerate(p.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
    try:
        obj = json.loads(line)
    except Exception:
        continue
    if obj.get("type") == "assistant":
        msg = obj.get("message", {})
        for c in msg.get("content", []):
            if c.get("type") == "text":
                txt = c.get("text", "").strip()
                if txt:
                    out.append((i, txt[:600]))
print(f"TOTAL_ASSISTANT_TEXTS={len(out)}")
for i, t in out[-12:]:
    print(f"--- L{i} ---")
    print(t)
