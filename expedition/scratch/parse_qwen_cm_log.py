import json

log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_finish.log"
with open(log, encoding="utf-8", errors="replace") as f:
    for i, line in enumerate(f):
        if not line.startswith("{"):
            continue
        obj = json.loads(line)
        t = obj.get("type")
        msg = obj.get("message", {})
        content = msg.get("content", [])
        if isinstance(content, list):
            for c in content:
                ct = c.get("type")
                if ct == "tool_use":
                    inp = str(c.get("input", ""))[:110].replace("\n", " ")
                    print(f"[{i}] TOOL {c.get('name')}: {inp}")
                elif ct == "text":
                    txt = c.get("text", "").strip().replace("\n", " ")
                    if txt:
                        print(f"[{i}] TXT: {txt[:140]}")
                elif ct == "tool_result":
                    out = str(c.get("content", "")).strip().replace("\n", " ")
                    if "qwen_cm_asd_probe" in out or "PASS" in out or "FAIL" in out or "ERROR" in out or i >= 30:
                        print(f"[{i}] RES: {out[:145]}")
