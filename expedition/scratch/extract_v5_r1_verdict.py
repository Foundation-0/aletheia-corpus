import json, pathlib
p = pathlib.Path.home() / "Projects/expedition/scratch/sprint_dec24/wd_csd_triton_decode/blinded_audit_wd_csd_v5_r1_glm.log"
texts = []
for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
    if line.startswith("{"):
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "text":
            t = (obj.get("part") or {}).get("text") or obj.get("text") or ""
            if t.strip():
                texts.append(t.strip())
body = texts[-1] if texts else "NO_TEXT"
lines = body.splitlines()
for ln in lines[:45]:
    print(ln[:160])
print(f"--- TOTAL_LINES={len(lines)} ---")
