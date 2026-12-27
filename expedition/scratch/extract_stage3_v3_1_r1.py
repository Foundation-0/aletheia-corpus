import json
from pathlib import Path

log_p = Path.home() / "Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_1_r1_audit.log"
out_p = Path.home() / "Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/BLINDED_STAGE3_V3_1_R1_REPORT.md"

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

body = "\n\n".join(texts).strip()
if not body:
    body = log_p.read_text(encoding="utf-8", errors="replace")[-8000:]

out_p.write_text(body + "\n", encoding="utf-8")
lines = body.splitlines()
print(f"WRITTEN {out_p} bytes={len(body)} lines={len(lines)}")
for ln in lines[-35:]:
    print(ln[:160])
