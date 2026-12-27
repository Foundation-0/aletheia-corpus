import json, sys
raw = open(sys.argv[1], encoding="utf-8", errors="replace").read()
idx = raw.find("[")
data = json.loads(raw[idx:])
out = []
for m in data:
    if not isinstance(m, dict) or m.get("role") != "assistant":
        continue
    c = m.get("content")
    if isinstance(c, str) and c.strip():
        out.append(c)
    elif isinstance(c, list):
        parts = [p.get("text", "") for p in c if isinstance(p, dict) and p.get("text")]
        if parts:
            out.append("\n".join(parts))
text = out[-1] if out else f"NO_ASSISTANT_TEXT total_msgs={len(data)} roles={[m.get('role') for m in data[-5:] if isinstance(m, dict)]}"
for line in text.splitlines()[:40]:
    print(line[:180])
