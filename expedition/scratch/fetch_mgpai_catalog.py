import json
import urllib.request
from pathlib import Path

OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")


def fetch_json(url: str) -> object:
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=20) as resp:
        return json.loads(resp.read().decode("utf-8", errors="replace"))


def main() -> None:
    cat = fetch_json("https://mgpai.sh/math/catalog.json")
    (OUT_DIR / "mgpai_math_catalog.json").write_text(json.dumps(cat, indent=2))
    if isinstance(cat, dict):
        print("CATALOG_TYPE=dict KEYS=", list(cat.keys())[:15])
        for k, v in cat.items():
            if isinstance(v, list):
                print(f"LIST {k}: len={len(v)}")
                for item in v[:25]:
                    if isinstance(item, dict):
                        slug = item.get("slug") or item.get("id") or item.get("title") or ""
                        title = item.get("title") or item.get("name") or ""
                        repo = item.get("repo") or item.get("github") or item.get("github_url") or item.get("url") or ""
                        status = item.get("status") or item.get("tag") or ""
                        print(f"  - {slug} | {status} | {str(title)[:60]} | {str(repo)[:55]}")
                    else:
                        print("  -", str(item)[:130])
    elif isinstance(cat, list):
        print(f"CATALOG_TYPE=list len={len(cat)}")
        for item in cat[:25]:
            if isinstance(item, dict):
                print("  -", item.get("slug") or item.get("id"), "|", str(item.get("title", ""))[:60], "|", str(item.get("repo") or item.get("github") or "")[:55])
            else:
                print("  -", str(item)[:130])


if __name__ == "__main__":
    main()
