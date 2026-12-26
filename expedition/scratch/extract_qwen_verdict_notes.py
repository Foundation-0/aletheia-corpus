import json
log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_write.log"
lines = open(log, encoding="utf-8", errors="replace").read().splitlines()
obj = json.loads(lines[18])
for c in obj.get("message", {}).get("content", []):
    if c.get("type") == "thinking":
        thk = c.get("thinking", "")
        print("THK_LEN:", len(thk))
        # Extract verdict / blocking / minor mentions
        for line in thk.splitlines():
            low = line.lower()
            if any(k in low for k in ("verdict", "blocking", "minor", "gap", "error", "bug", "pass", "fail", "issue", "theorem 1", "theorem 2", "theorem 3", "n2")):
                print(" ", line.strip()[:150])
