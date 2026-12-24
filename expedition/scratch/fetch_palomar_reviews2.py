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

req = urllib.request.Request("https://submit.palomar-registry.org/status.js", headers={"User-Agent": "Aletheia-Palomar-Check/1.0"})
js = urllib.request.urlopen(req, timeout=20).read().decode("utf-8", errors="replace")
for m in re.finditer(r"/api/review", js):
    s = max(0, m.start() - 120)
    e = min(len(js), m.end() + 260)
    print("CTX:", js[s:e].replace("\n", " "))

# Try Authorization Bearer and X-Submission-Token and ?token= with /api/review/<id>
for name, tok in TOKENS:
    sub = json.load(open(os.path.join(BASE, f"palomar_{name}.json"), encoding="utf-8"))
    sid = sub.get("id", "")
    urls = [
        (f"https://submit.palomar-registry.org/api/review?id={sid}&token={tok}", {}),
        (f"https://submit.palomar-registry.org/api/review/{sid}?token={tok}", {}),
        (f"https://submit.palomar-registry.org/api/review?token={tok}", {"Authorization": f"Bearer {tok}"}),
        ("https://submit.palomar-registry.org/api/review", {"Authorization": f"Bearer {tok}"}),
    ]
    fetched = False
    for url, hdrs in urls:
        h = {"User-Agent": "Aletheia-Palomar-Check/1.0"}
        h.update(hdrs)
        try:
            r = urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=20)
            body = r.read().decode("utf-8", errors="replace")
            out = os.path.join(BASE, f"palomar_review_{name}.json")
            with open(out, "w", encoding="utf-8") as f:
                f.write(body)
            print(f"OK {name} ({sid}) via {url}: {len(body)} B")
            fetched = True
            break
        except urllib.error.HTTPError as e:
            pass
    if not fetched:
        print(f"NOT_FETCHED {name} ({sid})")
