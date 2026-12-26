import json
from pathlib import Path

logp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/blinded_audit_274a2_astra.jsonl")
outp = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/LPI274A2_BLINDED_REFEREE_ASTRA63.md")
outp.parent.mkdir(parents=True, exist_ok=True)
texts = []
for line in logp.read_text(encoding="utf-8", errors="replace").splitlines():
    try:
        o = json.loads(line)
    except Exception:
        continue
    if o.get("type") == "item.completed":
        it = o.get("item", {})
        if it.get("type") == "agent_message" and it.get("text"):
            texts.append(it["text"])
    elif o.get("type") == "result" and isinstance(o.get("result"), str):
        texts.append(o["result"])
final_txt = texts[-1] if texts else "MISSING"
outp.write_text(final_txt + "\n", encoding="utf-8")
print("SAVED_274A2_REFEREE_LINES", len(final_txt.splitlines()), "BYTES", len(final_txt))
