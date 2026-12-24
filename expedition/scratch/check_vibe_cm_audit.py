import os

for p in (
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md",
    "/var/tmp/blind_eu_cm_asd_check.py",
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_blind_audit_cm_asd_receipt.txt",
):
    print(p, "EXISTS:", os.path.exists(p), "SIZE:", os.path.getsize(p) if os.path.exists(p) else 0)

log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_vibe_blind_audit_cm_asd.log"
txt = open(log, encoding="utf-8", errors="replace").read()
# Find last 8 "content" or "command" or "path" snippets near end
print("LOG_BYTES:", len(txt))
tail = txt[-3500:]
for line in tail.splitlines()[-28:]:
    print(line[:150])
