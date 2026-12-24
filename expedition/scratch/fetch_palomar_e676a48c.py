import json
import re
import urllib.request
from pathlib import Path

TOKEN = "e676a48c36c291ff532eb5656b324c940b1b539144e312cea8af73a3b5b8de53"
OUT = Path.home() / "Projects" / "expedition" / "scratch"


def fetch(url: str, headers: dict | None = None) -> str:
    hdrs = {"User-Agent": "Mozilla/5.0"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.read().decode("utf-8", errors="replace")


def main() -> None:
    sr = fetch("https://submit.palomar-registry.org/submission-request.js")
    hdr_candidates = [
        {"Authorization": f"Bearer {TOKEN}"},
        {"X-Submission-Token": TOKEN},
        {"X-Palomar-Token": TOKEN},
    ]
    for m in re.findall(r"""['"]([xX]-[a-zA-Z0-9-]+)['"]""", sr):
        hdr_candidates.insert(0, {m: TOKEN})
    raw = None
    for hdr in hdr_candidates:
        try:
            raw = fetch("https://submit.palomar-registry.org/api/submission", headers=hdr)
            break
        except Exception:
            continue
    if raw is None:
        print("FETCH_FAILED")
        return
    data = json.loads(raw)
    (OUT / "palomar_audit_e676a48c.json").write_text(json.dumps(data, indent=2), encoding="utf-8")
    # Save readable review markdown
    lines = ["# Palomar Audit e676a48c\n"]
    for k in ("id", "status", "title", "repo_url", "repository_url", "branch", "commit_sha", "commit", "submitted_at", "updated_at"):
        if k in data:
            lines.append(f"- **{k}:** {data[k]}")
    def walk(obj, prefix=""):
        if isinstance(obj, dict):
            for k, v in obj.items():
                if isinstance(v, str) and len(v) > 40:
                    lines.append(f"\n## {prefix}{k}\n{v}\n")
                else:
                    walk(v, f"{prefix}{k}.")
        elif isinstance(obj, list):
            for idx, item in enumerate(obj):
                walk(item, f"{prefix}[{idx}].")
    walk(data)
    (OUT / "palomar_audit_e676a48c_review.md").write_text("\n".join(lines), encoding="utf-8")
    print("KEYS:", sorted(data.keys()))
    for k in ("id", "status", "title", "repo_url", "repository_url", "branch", "commit_sha", "commit"):
        if k in data:
            print(f"{k}={data[k]}")
    # Print short snippet of any review/feedback/audit fields
    for k, v in data.items():
        if any(w in k.lower() for w in ("review", "audit", "comment", "feedback", "check", "verdict", "message", "note", "error")):
            s = json.dumps(v) if not isinstance(v, str) else v
            print(f"FIELD {k}: {s[:200]}")


if __name__ == "__main__":
    main()
