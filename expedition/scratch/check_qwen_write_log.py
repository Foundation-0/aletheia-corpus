import json, os

rep = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md"
print("REPORT_EXISTS:", os.path.exists(rep), "SIZE:", os.path.getsize(rep) if os.path.exists(rep) else 0)
log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_write.log"
lines = open(log, encoding="utf-8", errors="replace").read().splitlines()
print("LINES:", len(lines))
for i, line in enumerate(lines[-20:], max(0, len(lines)-20)):
    if not line.startswith("{"):
        print(f"[{i}] RAW: {line[:140]}")
        continue
    obj = json.loads(line)
    for c in obj.get("message", {}).get("content", []):
        ct = c.get("type")
        if ct == "tool_use":
            print(f"[{i}] USE {c.get('name')}: {str(c.get('input',''))[:120].replace(chr(10),' ')}")
        elif ct == "text":
            t = c.get("text","").strip().replace("\n"," ")
            if t:
                print(f"[{i}] TXT: {t[:150]}")
        elif ct == "thinking":
            t = c.get("thinking","").strip().replace("\n"," ")
            if t:
                print(f"[{i}] THK: {t[-180:]}")
