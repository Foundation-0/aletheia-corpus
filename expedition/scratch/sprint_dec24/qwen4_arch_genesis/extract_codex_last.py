import json
import sys
from pathlib import Path

log_path = Path(sys.argv[1])
out_path = Path(sys.argv[2])
msgs = []
errors = []
tail_types = []
for raw in log_path.read_text(encoding="utf-8", errors="replace").splitlines():
    s = raw.strip()
    if not s.startswith("{"):
        if s:
            errors.append(s[:160])
        continue
    try:
        obj = json.loads(s)
    except Exception:
        continue
    t = obj.get("type", "")
    tail_types.append(t)
    if t in ("error", "turn.failed"):
        errors.append(json.dumps(obj)[:200])
    item = obj.get("item") if isinstance(obj, dict) else None
    if isinstance(item, dict) and item.get("type") == "agent_message" and isinstance(item.get("text"), str):
        msgs.append(item["text"])
final = msgs[-1] if msgs else ""
out_path.write_text(final + ("\n" if final and not final.endswith("\n") else ""), encoding="utf-8")
print(f"msgs={len(msgs)} last_len={len(final)} tail_types={tail_types[-6:]}")
for e in errors[-4:]:
    print("ERR:", e)
