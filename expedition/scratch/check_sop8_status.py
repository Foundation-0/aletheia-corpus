import json, subprocess

log = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_vibe_sop8_pass164.log"
txt = open(log, encoding="utf-8", errors="replace").read()
print("LOG_BYTES:", len(txt))
# Check if math0 CI or aletheia#156 appeared in log
for pat in ("49534385079", "verify-r4-r5", "SECRET_SCRUB", "SHA256SUMS", "git push", "Pass #164"):
    idx = txt.rfind(pat)
    if idx != -1:
        print(f"HIT[{pat}]:", txt[max(0,idx-60):idx+180].replace("\n", " "))

st = subprocess.check_output(["git", "-C", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus", "status", "-sb"], text=True)
print("CORPUS_GIT:", st.strip()[:250])
