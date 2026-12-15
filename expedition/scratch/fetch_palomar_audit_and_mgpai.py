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


def fetch_palomar_audit() -> None:
    endpoints = [
        f"https://submit.palomar-registry.org/api/status/{TOKEN}",
        f"https://submit.palomar-registry.org/api/submission/{TOKEN}",
        f"https://submit.palomar-registry.org/api/submissions/{TOKEN}",
    ]
    # First inspect /s HTML to discover exact API path if needed
    html = fetch_text("https://submit.palomar-registry.org/s")
    api_matches = sorted(set(re.findall(r"""['"](/api/[^'"`\s]+|https://[^'"`\s]+api[^'"`\s]*)['"]""", html)))
    for m in api_matches:
        if m.startswith("/api/"):
            base = "https://submit.palomar-registry.org" + m.rstrip("/")
            endpoints.insert(0, f"{base}/{TOKEN}")
            endpoints.insert(0, f"{base}?token={TOKEN}")
    # Also check JS bundle refs
    js_refs = re.findall(r"""src=['"]([^'"]+\.js[^'"]*)['"]""", html)
    for ref in js_refs[:3]:
        js_url = ref if ref.startswith("http") else f"https://submit.palomar-registry.org/{ref.lstrip('/')}"
        try:
            js = fetch_text(js_url)
            for m in re.findall(r"""['"`](/api/[^'"`\s$]+)['"`]""", js):
                base = "https://submit.palomar-registry.org" + m.rstrip("/")
                endpoints.insert(0, f"{base}/{TOKEN}")
                endpoints.insert(0, f"{base}?token={TOKEN}")
        except Exception:
            pass
    seen = set()
    ordered = []
    for u in endpoints:
        if u not in seen:
            seen.add(u)
            ordered.append(u)
    result = {"tried": ordered, "api_matches": api_matches, "js_refs": js_refs, "data": None}
    for url in ordered:
        try:
            raw = fetch_text(url)
            data = json.loads(raw)
            result["matched_url"] = url
            result["data"] = data
            break
        except Exception as exc:
            result.setdefault("errors", []).append(f"{url}: {exc}")
    (OUT_DIR / "palomar_audit_93d90bf3.json").write_text(json.dumps(result, indent=2))
    if result["data"] is not None:
        d = result["data"]
        print(f"PALOMAR_MATCH={result['matched_url']}")
        if isinstance(d, dict):
            print("PALOMAR_KEYS=" + ",".join(sorted(d.keys())[:20]))
            for k in ("status", "verdict", "title", "repo", "repo_url", "branch", "commit", "summary", "state"):
                if k in d and d[k] is not None:
                    print(f"PALOMAR_{k.upper()}={str(d[k])[:140]}")
    else:
        print(f"PALOMAR_FETCH=FAILED api_matches={api_matches} js_refs={js_refs}")


def fetch_mgpai() -> None:
    html = fetch_text("https://mgpai.sh/math")
    links = sorted(set(re.findall(r"""https?://[^\s"'<>)]+""", html)))
    gh_links = [u for u in links if "github.com" in u]
    rel_links = sorted(set(re.findall(r"""href=['"](/[^'"]+)['"]""", html)))
    text_clean = re.sub(r"<script[^>]*>.*?</script>", " ", html, flags=re.S | re.I)
    text_clean = re.sub(r"<style[^>]*>.*?</style>", " ", text_clean, flags=re.S | re.I)
    text_clean = re.sub(r"<[^>]+>", "\n", text_clean)
    lines = [ln.strip() for ln in text_clean.splitlines() if ln.strip()]
    out = {
        "url": "https://mgpai.sh/math",
        "github_links": gh_links,
        "all_links": links,
        "rel_links": rel_links,
        "text_lines": lines[:200],
    }
    (OUT_DIR / "mgpai_math_portal_dag.json").write_text(json.dumps(out, indent=2))
    print(f"MGPAI_GH_COUNT={len(gh_links)} REL_COUNT={len(rel_links)} TEXT_LINES={len(lines)}")
    for u in gh_links[:15]:
        print(f"  GH: {u[:135]}")


if __name__ == "__main__":
    fetch_palomar_audit()
    fetch_mgpai()
