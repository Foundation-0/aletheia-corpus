import json
import re
import urllib.request
from pathlib import Path

TOKEN = "93d90bf315e221d084319c69f66edc66e5d46cbb771d4f38af29b0dde61839aa"
OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")


def fetch_text(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read().decode("utf-8", errors="replace")


def fetch_palomar() -> None:
    js = fetch_text("https://submit.palomar-registry.org/status.js")
    (OUT_DIR / "palomar_status_js.txt").write_text(js)
    fetches = re.findall(r"fetch\(([^)]+)\)", js)
    urls = re.findall(r"""[`'"](https?://[^`'"\s]+|/[a-zA-Z0-9_./${}-]+)[`'"]""", js)
    print("STATUS_JS_LEN=", len(js))
    print("FETCH_CALLS=", fetches[:6])
    # Try to construct endpoint from fetch calls / urls
    candidates = []
    for u in urls:
        if any(k in u.lower() for k in ("status", "subm", "api", "token", "check", "audit", "s/", "result")):
            u2 = re.sub(r"\$\{[^}]+\}", TOKEN, u)
            if u2.startswith("/"):
                u2 = "https://submit.palomar-registry.org" + u2
            candidates.append(u2)
            if TOKEN not in u2:
                candidates.append(u2.rstrip("/") + "/" + TOKEN)
                candidates.append(u2 + ("&" if "?" in u2 else "?") + "token=" + TOKEN)
    seen = set()
    tried = []
    for c in candidates:
        if c in seen:
            continue
        seen.add(c)
        tried.append(c)
        try:
            raw = fetch_text(c)
            if raw.strip().startswith("{") or raw.strip().startswith("["):
                data = json.loads(raw)
                (OUT_DIR / "palomar_audit_93d90bf3.json").write_text(json.dumps({"url": c, "data": data}, indent=2))
                print("MATCHED_API=", c)
                print("KEYS=", sorted(data.keys()) if isinstance(data, dict) else type(data).__name__)
                return
        except Exception:
            pass
    print("TRIED_COUNT=", len(tried))
    for t in tried[:8]:
        print("  TRIED:", t[:135])


def inspect_mgpai_dag() -> None:
    dag = json.loads((OUT_DIR / "mgpai_math_portal_dag.json").read_text())
    rels = [r for r in dag["rel_links"] if r.startswith("/math/") or r.startswith("/p/") or "/math" in r]
    print(f"MGPAI_PROBLEM_RELS={len(rels)} (of {len(dag['rel_links'])} total rel_links)")
    for r in dag["rel_links"][:25]:
        print("  REL:", r[:130])


if __name__ == "__main__":
    fetch_palomar()
    inspect_mgpai_dag()
