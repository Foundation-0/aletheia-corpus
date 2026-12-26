txt = open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_vibe_sop8_pass164.log", encoding="utf-8", errors="replace").read()
idx = txt.rfind("--log-failed")
if idx != -1:
    print(txt[idx:idx+3500])
else:
    print("NOT_FOUND")
