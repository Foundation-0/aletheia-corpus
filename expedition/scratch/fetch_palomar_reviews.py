import json
import os
import re
import urllib.request
import urllib.error

TOKENS = [
    ("sub1", "c25f4cb6f8bcf270350409cbeab5b77b7318e017c3d0d7526b456e2fe1814c96"),
    ("sub2", "45b5e37eb7d69e31a149ab3c13a2c9a82f8951a4ecb20c4dd650de411102acaa"),
]
BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch"

def get_text(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Aletheia-Palomar-Check/1.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.status, resp.read().decode("utf-8", errors="replace")

_, js = get_text("https://submit.palomar-registry.org/status.js")
endpoints = sorted(set(re.findall(r"/api/[a-zA-Z0-9_/\-\$\{\}?=&.]+", js)))
print("ENDPOINTS:", endpoints)

probe = "/var/tmp/qwen_cm_asd_probe.py"
print("qwen_probe_exists:", os.path.exists(probe), "size:", os.path.getsize(probe) if os.path.exists(probe) else 0)

for name, tok in TOKENS:
    sub = json.load(open(os.path.join(BASE, f"palomar_{name}.json"), encoding="utf-8"))
    print(f"=== {name} ({sub.get('id')}) events ===")
    for ev in sub.get("events", []):
        print(" ", ev)
    for ep in endpoints:
        if "review" in ep and "consent" not in ep and "{" not in ep:
            url = f"https://submit.palomar-registry.org{ep}?token={tok}"
            try:
                st, body = get_text(url)
                out = os.path.join(BASE, f"palomar_review_{name}.txt")
                with open(out, "w", encoding="utf-8") as f:
                    f.write(body)
                print(f"FETCHED {name} {ep}: status={st} bytes={len(body)}")
            except urllib.error.HTTPError as e:
                print(f"ERR {name} {ep}: HTTP {e.code}")
