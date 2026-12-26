import os, json

report = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md"
print("REPORT_EXISTS:", os.path.exists(report), "SIZE:", os.path.getsize(report) if os.path.exists(report) else 0)

log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_finish.log"
with open(log, encoding="utf-8", errors="replace") as f:
    text = f.read()
lines = text.splitlines()
print("LOG_LINES:", len(lines), "BYTES:", len(text))
for l in lines[-25:]:
    print(l[:155])
