import json

log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_finish.log"
with open(log, encoding="utf-8", errors="replace") as f:
    for i, line in enumerate(f):
        if i < 27 or not line.startswith("{"):
            continue
        obj = json.loads(line)
        msg = obj.get("message", {})
        content = msg.get("content", [])
        if isinstance(content, list):
            for c in content:
                ct = c.get("type")
                if ct == "text":
                    print(f"[{i} TXT] {c.get('text','').strip()[:350]}")
                elif ct == "tool_result":
                    print(f"[{i} RES] {str(c.get('content','')).strip()[:350]}")
