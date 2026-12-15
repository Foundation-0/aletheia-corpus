import json, os

chk = "/var/tmp/qwen_cm_asd_checker.out"
print("CHECKER_OUT:", open(chk).read().strip() if os.path.exists(chk) else "MISSING")

log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_finish.log"
with open(log, encoding="utf-8", errors="replace") as f:
    for i, line in enumerate(f):
        if i < 31 or not line.startswith("{"):
            continue
        obj = json.loads(line)
        content = obj.get("message", {}).get("content", [])
        if isinstance(content, list):
            for c in content:
                ct = c.get("type")
                if ct == "thinking":
                    print(f"[{i} THK] {c.get('thinking','')[-450:].replace(chr(10), ' ')}")
                elif ct == "tool_use":
                    print(f"[{i} USE] {c.get('name')} {str(c.get('input',''))[:220].replace(chr(10),' ')}")
