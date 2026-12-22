import json, pathlib
log = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/lpi274a3_blinded_referee_r2_astra63.jsonl")
out = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/LPI274A3_BLINDED_REFEREE_R2_ASTRA63.md")
texts = []
for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
    if not line.strip():
        continue
    try:
        obj = json.loads(line)
    except Exception:
        continue
    item = obj.get("item") if isinstance(obj, dict) else None
    if isinstance(item, dict) and item.get("type") == "agent_message" and item.get("text"):
        texts.append(item["text"])
    elif isinstance(obj, dict) and obj.get("type") == "message" and obj.get("role") == "assistant":
        c = obj.get("content", "")
        if isinstance(c, str) and c.strip():
            texts.append(c)
final = texts[-1] if texts else "NO_AGENT_MESSAGE_FOUND"
out.write_text("# LPI-274A3 Blinded Round 2 Referee (`codex/gpt-6.3-astra`)\n\n" + final + "\n", encoding="utf-8")
print(f"WROTE {out} bytes={out.stat().st_size} lines={len(out.read_text().splitlines())}")
for ln in final.splitlines():
    if any(k in ln.lower() for k in ("verdict:", "defect", "self-assign", "exact_tie", "gap", "partial", "fixable", "blocking")):
        print(ln[:160])
