import json
import sys
from pathlib import Path

raw = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
idx = raw.find("\n[")
text = raw[idx + 1 :] if idx != -1 else raw[raw.find("[") :]
data = json.loads(text)
out = ""
for m in reversed(data):
    if not isinstance(m, dict) or m.get("role") != "assistant":
        continue
    c = m.get("content")
    if isinstance(c, str) and c.strip():
        out = c
        break
    if isinstance(c, list):
        parts = [b.get("text", "") for b in c if isinstance(b, dict) and b.get("type") == "text"]
        joined = "\n".join(p for p in parts if p)
        if joined.strip():
            out = joined
            break
Path(sys.argv[2]).write_text(out + ("\n" if out and not out.endswith("\n") else ""), encoding="utf-8")
print(f"extracted_chars={len(out)} lines={out.count(chr(10)) + (1 if out else 0)}")
