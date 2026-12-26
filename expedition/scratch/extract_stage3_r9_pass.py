import json, pathlib
d = pathlib.Path.home() / "Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_fused_fc_static_deep"
texts = []
for line in (d / "blinded_audit_stage3_r9_glm.log").read_text(encoding="utf-8", errors="replace").splitlines():
    if line.startswith("{"):
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "text":
            t = (obj.get("part") or {}).get("text") or obj.get("text") or ""
            if "VERDICT: PASS" in t:
                texts.append(t)
if not texts:
    raise SystemExit("NO_PASS_TEXT_FOUND")
body = texts[-1]
idx = body.find("VERDICT: PASS")
out = d / "BLINDED_STAGE3_R9_PASS_REPORT.md"
out.write_text(body[idx:].rstrip() + "\n", encoding="utf-8")
print("WROTE", len(body[idx:].splitlines()), "lines to", out.name)
