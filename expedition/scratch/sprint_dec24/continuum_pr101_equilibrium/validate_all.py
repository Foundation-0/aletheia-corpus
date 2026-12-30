import json
from pathlib import Path
p = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl")
n = 0
for i, l in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
    json.loads(l)
    n += 1
print("ALL JSONL LINES VALID:", n)
last = json.loads(p.read_text(encoding="utf-8").splitlines()[-1])
print("LAST ID:", last["id"], "KEYS:", sorted(last.keys()))
