#!/usr/bin/env python3
"""Wave-36 depth-1/2 web fetch: license terms, desertant.com pages, arXiv abstracts. Stdlib only."""
import html
import json
import re
import urllib.request
from pathlib import Path

OUT = Path(__file__).resolve().parent
UA = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) expedition-wave36-research"}


def fetch(url, timeout=30):
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", errors="replace"), r.status, r.geturl()


def to_text(h):
    h = re.sub(r"<script[\s\S]*?</script>|<style[\s\S]*?</style>", " ", h, flags=re.I)
    h = re.sub(r"<[^>]+>", " ", h)
    h = html.unescape(h)
    return re.sub(r"[ \t]+", " ", re.sub(r"\n\s*\n+", "\n", h)).strip()


def links(h, base):
    from urllib.parse import urljoin
    out = set()
    for m in re.finditer(r'href=["\']([^"\']+)["\']', h):
        u = urljoin(base, m.group(1))
        if u.startswith("http"):
            out.add(u.split("#")[0])
    return sorted(out)


targets = {
    "license": "https://license.desertant.com/",
    "home": "https://desertant.com/",
    "schemer_page": "https://desertant.com/models/schemer/",
    "docs_schemer": "https://desertant.com/docs/schemer/",
    "arxiv_2412.13663": "https://arxiv.org/abs/2412.13663",
    "arxiv_2509.06888": "https://arxiv.org/abs/2509.06888",
}
res = {}
for name, url in targets.items():
    try:
        body, status, final = fetch(url)
        text = to_text(body)
        (OUT / f"web_{name}.txt").write_text(text, encoding="utf-8")
        res[name] = {"url": url, "final": final, "status": status, "chars": len(text),
                     "links": links(body, final)}
        print(f"{name}: {status} {len(text)} chars -> {final}", flush=True)
    except Exception as e:
        res[name] = {"url": url, "error": repr(e)[:250]}
        print(f"{name}: ERR {e!r}", flush=True)

(OUT / "web_summary.json").write_text(json.dumps(res, indent=2, sort_keys=True), encoding="utf-8")
print("DONE")
