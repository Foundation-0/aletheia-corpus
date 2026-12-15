import json
import os
import urllib.request
import urllib.error

TOKENS = [
    ("sub1", "c25f4cb6f8bcf270350409cbeab5b77b7318e017c3d0d7526b456e2fe1814c96"),
    ("sub2", "45b5e37eb7d69e31a149ab3c13a2c9a82f8951a4ecb20c4dd650de411102acaa"),
]
BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch"

def fetch_json(url, out_path):
    req = urllib.request.Request(url, headers={"User-Agent": "Aletheia-Palomar-Check/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            with open(out_path, "w", encoding="utf-8") as f:
                f.write(raw)
            return resp.status, json.loads(raw)
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(body)
        return e.code, {"error": body[:400]}
    except Exception as e:
        return -1, {"error": str(e)}

for name, tok in TOKENS:
    sub_path = os.path.join(BASE, f"palomar_{name}.json")
    print(f"=== {name.upper()} ===")
    if os.path.exists(sub_path):
        with open(sub_path, encoding="utf-8") as f:
            sub = json.load(f)
        keys = list(sub.keys()) if isinstance(sub, dict) else [type(sub).__name__]
        print("sub_keys:", keys)
        if isinstance(sub, dict):
            for k in ("id", "submission_id", "title", "repo", "repo_url", "branch", "commit", "commit_sha", "status", "stage", "verdict", "result", "decision", "certificate_id", "error", "message", "updated_at"):
                if k in sub and sub[k] is not None:
                    v = str(sub[k]).replace("\n", " ")[:180]
                    print(f"  {k}: {v}")
            for k, v in sub.items():
                if k not in ("id", "submission_id", "title", "repo", "repo_url", "branch", "commit", "commit_sha", "status", "stage", "verdict", "result", "decision", "certificate_id", "error", "message", "updated_at"):
                    s = json.dumps(v, ensure_ascii=False) if isinstance(v, (dict, list)) else str(v)
                    print(f"  +{k}: {s[:200]}")
    rev_path = os.path.join(BASE, f"palomar_review_{name}.json")
    code, rev = fetch_json(f"https://submit.palomar-registry.org/api/review?token={tok}", rev_path)
    print(f"review_http: {code}")
    if isinstance(rev, dict):
        for k, v in list(rev.items())[:12]:
            s = json.dumps(v, ensure_ascii=False) if isinstance(v, (dict, list)) else str(v)
            print(f"  rev.{k}: {s[:240]}")
    else:
        print("  rev:", str(rev)[:240])

probe = "/var/tmp/qwen_cm_asd_probe.py"
print("qwen_probe_exists:", os.path.exists(probe), "size:", os.path.getsize(probe) if os.path.exists(probe) else 0)
