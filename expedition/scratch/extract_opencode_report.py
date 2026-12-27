import json
import sys
from pathlib import Path

log_p = Path(sys.argv[1])
out_p = Path(sys.argv[2])
texts = []
for raw in log_p.read_text(encoding="utf-8", errors="replace").splitlines():
    raw = raw.strip()
    if not raw.startswith("{"):
        continue
    try:
        ev = json.loads(raw)
    except json.JSONDecodeError:
        continue
    part = ev.get("part") or {}
    if ev.get("type") == "text" and isinstance(part.get("text"), str):
        texts.append(part["text"])

body = "\n\n".join(texts).strip() or log_p.read_text(encoding="utf-8", errors="replace")[-8000:]
out_p.write_text(body + "\n", encoding="utf-8")
lines = body.splitlines()
print(f"WRITTEN {out_p.name} bytes={len(body)} lines={len(lines)}")
for ln in lines:
    if any(k in ln for k in ("VERDICT:", "BLOCKER", "MINOR", "SHA256SUMS", "Conclusion", "PASS", "FAIL")):
        print(ln[:160])
