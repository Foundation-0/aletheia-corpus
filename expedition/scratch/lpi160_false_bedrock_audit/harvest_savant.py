import json
from pathlib import Path

log_p = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/savant_false_bedrock_v2.log")
out_p = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit/SAVANT_V2_HARVEST.md")

text = log_p.read_text(encoding="utf-8", errors="replace")
# OpenCode logs JSONL or mixed lines; extract all assistant text / reasoning / tool_use content
chunks = []
n_json = 0
for idx, ln in enumerate(text.splitlines()):
    s = ln.strip()
    if not s:
        continue
    if s.startswith("{"):
        try:
            obj = json.loads(s)
            n_json += 1
            t = obj.get("type", "")
            part = obj.get("part", {})
            if isinstance(part, dict):
                ptype = part.get("type", "")
                if ptype in ("text", "reasoning") and part.get("text"):
                    chunks.append(f"\n### [{ptype} L{idx+1}]\n{part['text']}\n")
                elif ptype == "tool":
                    tool = part.get("tool", "")
                    state = part.get("state", {})
                    inp = state.get("input", {}) if isinstance(state, dict) else {}
                    if tool in ("write", "edit") and isinstance(inp, dict):
                        chunks.append(f"\n### [TOOL {tool} {inp.get('filePath', inp.get('path',''))} L{idx+1}]\n{str(inp.get('content',''))}\n")
                    else:
                        chunks.append(f"\n### [TOOL {tool} L{idx+1}] {str(inp)[:200]}\n")
        except Exception:
            pass

harvest = "\n".join(chunks)
out_p.write_text(harvest, encoding="utf-8")
print(f"log_bytes={len(text):,} json_lines={n_json} chunks={len(chunks)} harvest_bytes={len(harvest):,}")
for c in chunks[-6:]:
    head = c.strip().splitlines()[0][:120]
    print("  tail:", head, f"({len(c)} B)")
