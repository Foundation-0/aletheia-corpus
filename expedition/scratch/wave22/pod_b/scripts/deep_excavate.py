#!/usr/bin/env python3
import json
import os
import re
import subprocess
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from urllib.parse import urljoin, urlparse

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b"
RAW = os.path.join(BASE, "raw")
CRAWL2 = os.path.join(RAW, "crawl2")
os.makedirs(CRAWL2, exist_ok=True)


class LinkTextParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.text = []
        self.in_a = False
        self.href = None
        self.atxt = []
        self.skip = False
        self.in_t = False
        self.title = ""

    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        if tag in ("script", "style"):
            self.skip = True
        if tag == "title":
            self.in_t = True
        if tag == "a" and "href" in d:
            self.in_a = True
            self.href = d["href"]
            self.atxt = []

    def handle_endtag(self, tag):
        if tag in ("script", "style"):
            self.skip = False
        if tag == "title":
            self.in_t = False
        if tag == "a" and self.in_a:
            self.links.append((" ".join("".join(self.atxt).split()), self.href))
            self.in_a = False
        if tag in ("p", "div", "li", "h1", "h2", "h3", "h4", "tr", "br", "section", "article", "pre"):
            self.text.append("\n")

    def handle_data(self, data):
        if self.in_t:
            self.title += data
        if not self.skip:
            self.text.append(data)
        if self.in_a:
            self.atxt.append(data)


def fetch_url(url, timeout=25):
    req = urllib.request.Request(
        url, headers={"User-Agent": "Mozilla/5.0 (compatible; ExpeditionScout/1.0)"}
    )
    with urllib.request.urlopen(req, timeout=timeout) as r:
        raw = r.read()
        ct = r.headers.get("Content-Type", "")
        return {"url": url, "final_url": r.geturl(), "status": r.status, "ct": ct, "raw": raw}


def extract_depth1_urls():
    d1 = json.load(open(os.path.join(RAW, "crawl_depth1.json")))
    blog_shiwei_links = json.load(open(os.path.join(RAW, "blog_shiwei_links.json")))
    blog_wenhao_links = json.load(open(os.path.join(RAW, "blog_wenhao_links.json")))
    arxiv_abs_links = json.load(open(os.path.join(RAW, "arxiv_abs_links.json")))

    print("=== Depth-1 links from Shiwei site & Wenhao site ===")
    all_links = []
    for src, pairs in (
        [("blog_shiwei", blog_shiwei_links), ("blog_wenhao", blog_wenhao_links), ("arxiv_abs", arxiv_abs_links)]
        + [(r["url"], r.get("links", [])) for r in d1]
    ):
        for txt, u in pairs:
            if not u.startswith(("http://", "https://")):
                continue
            pu = urlparse(u)
            if "#" in u and u.split("#")[0] == src.split("#")[0]:
                continue
            all_links.append((src, txt, u.split("#")[0]))

    # Deduplicate targets
    by_url = {}
    for src, txt, u in all_links:
        by_url.setdefault(u, []).append((src, txt))

    skip_domains = (
        "twitter.com", "x.com", "scholar.google.com", "linkedin.com", "unsplash.com",
        "jekyllrb.com", "pages.github.com", "reddit.com", "bibsonomy.org", "scixplorer.org",
        "connectedpapers.com", "litmaps.co", "scite.ai", "alphaxiv.org", "catalyzex.com",
        "dagshub.com", "gotit.pub", "sciencecast.org", "replicate.com", "txyz.ai",
        "influencemap.cmlab.dev", "core.ac.uk", "iarxiv.org", "info.arxiv.org",
    )

    targets = []
    for u in sorted(by_url):
        pu = urlparse(u)
        if any(d in pu.netloc for d in skip_domains):
            continue
        if pu.netloc == "arxiv.org" and not (pu.path.startswith("/abs/") or pu.path.startswith("/html/")):
            continue
        targets.append(u)

    print(f"Total unique filtered depth-1->2 targets: {len(targets)}")
    for u in targets:
        print(f"  {u}  <- from {by_url[u][0][0]} [{by_url[u][0][1][:40]}]")
    return targets, by_url


def crawl_targets(targets):
    def work(u):
        try:
            res = fetch_url(u, timeout=20)
            ct = res["ct"].lower()
            if "pdf" in ct or u.endswith(".pdf"):
                return {"url": u, "final_url": res["final_url"], "status": res["status"], "ct": ct, "bytes": len(res["raw"]), "links": []}
            p = LinkTextParser()
            p.feed(res["raw"].decode("utf-8", errors="replace"))
            links = [(t, urljoin(res["final_url"], h)) for t, h in p.links]
            clean = re.sub(r"\n{3,}", "\n\n", "".join(p.text)).strip()
            slug = re.sub(r"[^a-zA-Z0-9._-]+", "_", u)[:120]
            open(os.path.join(CRAWL2, f"{slug}.txt"), "w").write(clean)
            return {
                "url": u,
                "final_url": res["final_url"],
                "status": res["status"],
                "title": p.title.strip(),
                "text_len": len(clean),
                "links": links,
                "slug": slug,
            }
        except Exception as e:
            return {"url": u, "error": str(e)}

    with ThreadPoolExecutor(max_workers=10) as ex:
        res = list(ex.map(work, targets))
    open(os.path.join(RAW, "crawl_depth2.json"), "w").write(json.dumps(res, indent=2))
    ok = sum(1 for r in res if "error" not in r)
    print(f"\n=== Depth-2 Crawl done: {ok}/{len(res)} OK ===")
    for r in res:
        if "error" in r:
            print("  ERR", r["url"], r["error"])
        else:
            print(f"  OK {r['url']} | title={r.get('title','')[:50]} | len={r.get('text_len', r.get('bytes'))} | links={len(r.get('links', []))}")


if __name__ == "__main__":
    targets, by_url = extract_depth1_urls()
    crawl_targets(targets)
