import json
import urllib.request
from pathlib import Path

TOKEN = "e676a48c36c291ff532eb5656b324c940b1b539144e312cea8af73a3b5b8de53"
OUT = Path.home() / "Projects" / "expedition" / "scratch"
sub = json.loads((OUT / "palomar_audit_e676a48c.json").read_text(encoding="utf-8"))
sid = sub.get("id", "")
print("REPO:", sub.get("repo"), sub.get("repo_url"), sub.get("branch"), sub.get("ref"), sub.get("commit"))

urls = [
    ("https://submit.palomar-registry.org/api/review", {"Authorization": f"Bearer {TOKEN}"}),
    ("https://submit.palomar-registry.org/api/submission/review", {"Authorization": f"Bearer {TOKEN}"}),
    (f"https://submit.palomar-registry.org/api/review/{sid}", {"Authorization": f"Bearer {TOKEN}"}),
    (f"https://submit.palomar-registry.org/api/review?id={sid}&token={TOKEN}", {}),
]
for url, hdrs in urls:
    h = {"User-Agent": "Mozilla/5.0"}
    h.update(hdrs)
    try:
        raw = urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=20).read().decode("utf-8", errors="replace")
        print("SUCCESS:", url, len(raw))
        (OUT / "palomar_audit_e676a48c_review_full.json").write_text(raw, encoding="utf-8")
        try:
            d = json.loads(raw)
            if isinstance(d, dict):
                print("KEYS:", sorted(d.keys()))
                txt = d.get("review") or d.get("markdown") or d.get("body") or d.get("content") or json.dumps(d, indent=2)
                (OUT / "palomar_audit_e676a48c_review_body.md").write_text(str(txt), encoding="utf-8")
                for ln in str(txt).splitlines()[:25]:
                    print(" |", ln[:150])
        except Exception:
            (OUT / "palomar_audit_e676a48c_review_body.md").write_text(raw, encoding="utf-8")
            for ln in raw.splitlines()[:25]:
                print(" |", ln[:150])
        break
    except Exception as e:
        print("TRY_FAIL:", url, type(e).__name__, str(e)[:80])
