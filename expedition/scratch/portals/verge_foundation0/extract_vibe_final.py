import json
from pathlib import Path

log_p = Path.home() / "Projects/expedition/scratch/portals/verge_foundation0/nano_bsd_feasibility.log"
out_p = Path.home() / "Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_BSD_CANDIDATES_FEASIBILITY.md"
raw = log_p.read_text(encoding="utf-8", errors="replace")
idx = raw.find("\n[")
idx = idx + 1 if idx != -1 else raw.find("[")
data, _ = json.JSONDecoder().raw_decode(raw, idx)
msgs = [m.get("content", "") for m in data if isinstance(m, dict) and m.get("role") == "assistant" and isinstance(m.get("content"), str) and m.get("content").strip()]
text = msgs[-1] if msgs else "EMPTY"
out_p.write_text(text.rstrip() + "\n", encoding="utf-8")
print(f"wrote {len(text.splitlines())} lines ({len(text)} B)")
