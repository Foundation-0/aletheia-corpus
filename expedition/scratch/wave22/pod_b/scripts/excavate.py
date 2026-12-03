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
os.makedirs(os.path.join(RAW, "crawl"), exist_ok=True)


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


def fetch_html(url):
    req = urllib.request.Request(
        url, headers={"User-Agent": "Mozilla/5.0 (compatible; ExpeditionScout/1.0)"}
    )
    with urllib.request.urlopen(req, timeout=25) as r:
        raw = r.read()
        ct = r.headers.get("Content-Type", "")
        return {"url": url, "final_url": r.geturl(), "status": r.status, "ct": ct, "raw": raw}


def summarize_gh_initial():
    gh = json.load(open(os.path.join(RAW, "gh_initial.json")))
    tree = gh["molt_tree"].get("tree", [])
    print("=== hustvl/MoLT files (top & key) ===")
    print("Top-level:", [x["path"] for x in tree if "/" not in x["path"]])
    for x in tree:
        if x["type"] == "blob" and (
            x["path"].count("/") <= 2
            or any(
                k in x["path"].lower()
                for k in ["molt", "mola", "loop", "readme", "config", "model", "train", "eval"]
            )
        ):
            print(" ", x["path"], x.get("size"))

    print("\n=== hustvl recent 35 repos ===")
    hrepos = sorted(gh["hustvl_repos"], key=lambda r: r.get("pushed_at", ""), reverse=True)
    for r in hrepos[:35]:
        p = r.get("pushed_at", "")
        n = r.get("name", "")
        fk = r.get("fork")
        st = r.get("stargazers_count")
        br = r.get("default_branch")
        desc = r.get("description") or ""
        print(f"{p} | {n} | fork={fk} | stars={st} | br={br} | {desc}")

    print("\n=== Shiweiliuiiiiiii all 66 repos ===")
    srepos = sorted(gh["shiwei_repos"], key=lambda r: r.get("pushed_at", ""), reverse=True)
    for r in srepos:
        p = r.get("pushed_at", "")
        n = r.get("name", "")
        fk = r.get("fork")
        st = r.get("stargazers_count")
        br = r.get("default_branch")
        desc = r.get("description") or ""
        print(f"{p} | {n} | fork={fk} | stars={st} | br={br} | {desc}")

    txt = open(os.path.join(RAW, "arxiv_2611_34923.txt")).read()
    urls = sorted(set(re.findall(r"https?://[^\s\)\]\>,\"]+", txt)))
    print("\n=== URLs in MoLT PDF ===", len(urls))
    for u in urls:
        print(" ", u)


def crawl_depth1():
    seeds = [
        "https://shiweiliuiiiiiii.github.io/",
        "https://shiweiliuiiiiiii.github.io/blog/",
        "https://shiweiliuiiiiiii.github.io/publications/",
        "https://shiweiliuiiiiiii.github.io/wei-lab/",
        "https://shiweiliuiiiiiii.github.io/cv/",
        "https://wenhaochai.com/",
        "https://wenhaochai.com/blogs.html",
        "https://wenhaochai.com/exps/pretrain-ppl-eval.html",
        "https://eliebak.com/pretraining-index",
        "https://jiaxin-wen.github.io/blog/reward-hacking-propensity.html",
    ]

    def work(u):
        try:
            res = fetch_html(u)
            p = LinkTextParser()
            txt_raw = res["raw"].decode("utf-8", errors="replace")
            p.feed(txt_raw)
            links = [(t, urljoin(res["final_url"], h)) for t, h in p.links]
            clean = re.sub(r"\n{3,}", "\n\n", "".join(p.text)).strip()
            slug = re.sub(r"[^a-zA-Z0-9._-]+", "_", u)[:120]
            open(os.path.join(RAW, "crawl", f"{slug}.txt"), "w").write(clean)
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

    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(work, seeds))

    open(os.path.join(RAW, "crawl_depth1.json"), "w").write(json.dumps(results, indent=2))
    print("\n=== Depth-1 Crawl ===")
    for r in results:
        if "error" in r:
            print("ERR", r["url"], r["error"])
        else:
            u, ti, ln, nl = r["url"], r["title"][:60], r["text_len"], len(r["links"])
            print(f"OK {u} | title={ti} | len={ln} | links={nl}")


def scan_hf():
    def run_hf(args):
        r = subprocess.run(["hf"] + args + ["--format", "json"], capture_output=True, text=True)
        if r.returncode != 0:
            return {"error": r.stderr.strip(), "args": args}
        try:
            return json.loads(r.stdout)
        except Exception:
            return {"raw": r.stdout, "args": args}

    out = {}
    for author in ["Shiweiliuiiiiiii", "wchai", "wenhaochai", "hustvl", "Lego-X", "few-sh", "WEI-Lab", "shiweiliu"]:
        out[f"models_{author}"] = run_hf(["models", "list", "--author", author, "--limit", "50"])
        out[f"datasets_{author}"] = run_hf(["datasets", "list", "--author", author, "--limit", "50"])
        out[f"spaces_{author}"] = run_hf(["spaces", "list", "--author", author, "--limit", "50"])

    for q in ["MoLT", "InfiLoop", "FlashLoop", "AgenticPPL", "Shiwei Liu", "Looping Beyond Twice", "DepthBench", "Curse of Depth"]:
        out[f"search_models_{q}"] = run_hf(["models", "list", "--search", q, "--limit", "20"])
        out[f"search_datasets_{q}"] = run_hf(["datasets", "list", "--search", q, "--limit", "20"])

    open(os.path.join(RAW, "hf_initial.json"), "w").write(json.dumps(out, indent=2))
    print("\n=== Hugging Face Scan ===")
    for k, v in out.items():
        if isinstance(v, list) and len(v) > 0:
            ids = [x.get("id") for x in v[:15]]
            print(f"{k}: {len(v)} items -> {ids}")
        elif isinstance(v, dict) and "error" in v:
            err = v["error"]
            print(f"{k}: ERR {err}")


if __name__ == "__main__":
    summarize_gh_initial()
    crawl_depth1()
    scan_hf()
