import json
import re
import urllib.request
from pathlib import Path

TOKEN = "93d90bf315e221d084319c69f66edc66e5d46cbb771d4f38af29b0dde61839aa"
OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")


def fetch(url: str, headers: dict | None = None) -> str:
    hdrs = {"User-Agent": "Mozilla/5.0"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.read().decode("utf-8", errors="replace")


def main() -> None:
    sr = fetch("https://submit.palomar-registry.org/submission-request.js")
    (OUT_DIR / "palomar_submission_request_js.txt").write_text(sr)
    print("SUBM_REQ_JS:")
    for ln in sr.splitlines()[:25]:
        print(" ", ln[:135])
    # Extract header name or query pattern
    hdr_candidates = [
        {"Authorization": f"Bearer {TOKEN}"},
        {"X-Submission-Token": TOKEN},
        {"X-Palomar-Token": TOKEN},
    ]
    for m in re.findall(r"""['"]([xX]-[a-zA-Z0-9-]+)['"]""", sr):
        hdr_candidates.insert(0, {m: TOKEN})
    for hdr in hdr_candidates:
        try:
            raw = fetch("https://submit.palomar-registry.org/api/submission", headers=hdr)
            data = json.loads(raw)
            (OUT_DIR / "palomar_audit_93d90bf3.json").write_text(json.dumps(data, indent=2))
            print("SUCCESS_HEADER=", list(hdr.keys()))
            print("TOP_KEYS=", sorted(data.keys()) if isinstance(data, dict) else type(data).__name__)
            if isinstance(data, dict):
                for k in ("status", "title", "repo_url", "repository", "branch", "commit", "commit_sha", "verdict", "review_status", "stage"):
                    if k in data and data[k] is not None:
                        print(f"  {k}: {str(data[k])[:125]}")
            return
        except Exception as exc:
            print("FAIL", list(hdr.keys()), str(exc)[:90])


if __name__ == "__main__":
    main()
