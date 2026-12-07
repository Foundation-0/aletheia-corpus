#!/usr/bin/env python3
"""SOP-18 cycle-safe public excavation of https://aquariuslab.org/ and depth-1/2 links."""
import html
import json
import os
import re
import subprocess
import sys
import urllib.parse
import urllib.request
from pathlib import Path

ROOT_URL = "https://aquariuslab.org/"
UA = "Mozilla/5.0 (compatible; AletheiaPortalExcavator/1.0)"

def fetch_url(url: str, timeout: int = 15):
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            ctype = resp.headers.get("Content-Type", "")
            raw = resp.read(512 * 1024)
            return resp.status, ctype, raw.decode("utf-8", errors="replace"), resp.geturl()
    except Exception as e:
        return 0, "", f"FETCH_ERROR: {e}", url

def strip_html(doc: str) -> str:
    doc = re.sub(r"(?is)<(script|style|svg|noscript).*?</\1>", " ", doc)
    doc = re.sub(r"(?is)<[^>]+>", "\n", doc)
    doc = html.unescape(doc)
    lines = [re.sub(r"\s+", " ", ln).strip() for ln in doc.splitlines()]
    return "\n".join(ln for ln in lines if ln)

def extract_links(doc: str, base_url: str):
    hrefs = re.findall(r'(?i)href=["\']([^"\'#]+)["\']', doc)
    urls = []
    seen = set()
    for h in hrefs:
        if h.startswith(("mailto:", "javascript:", "tel:", "data:")):
            continue
        u = urllib.parse.urljoin(base_url, h)
        if u not in seen and u.startswith(("http://", "https://")):
            seen.add(u)
            urls.append(u)
    return urls

def main() -> int:
    home = Path(os.environ["HOME"])
    visited = {}
    dag = {"root": ROOT_URL, "nodes": {}, "edges": [], "github_targets": [], "arxiv_targets": []}

    queue = [(ROOT_URL, 0)]
    while queue and len(visited) < 25:
        url, depth = queue.pop(0)
        if url in visited:
            continue
        status, ctype, body, final_url = fetch_url(url)
        visited[url] = True
        text = strip_html(body) if "html" in ctype.lower() or "<html" in body.lower()[:500] else body[:20000]
        links = extract_links(body, final_url) if status == 200 else []
        dag["nodes"][url] = {
            "final_url": final_url, "depth": depth, "status": status,
            "content_type": ctype[:80], "text_len": len(text),
            "text_preview": text[:4000], "n_links": len(links),
        }
        for lk in links:
            dag["edges"].append([url, lk])
            if "github.com/" in lk and lk not in dag["github_targets"]:
                dag["github_targets"].append(lk)
            if "arxiv.org/" in lk and lk not in dag["arxiv_targets"]:
                dag["arxiv_targets"].append(lk)
            # Follow same-origin pages up to depth 2
            if depth < 2 and urllib.parse.urlparse(lk).netloc == urllib.parse.urlparse(ROOT_URL).netloc:
                if not any(lk.lower().endswith(ext) for ext in (".png", ".jpg", ".jpeg", ".gif", ".svg", ".ico", ".css", ".js", ".woff2", ".pdf", ".zip")):
                    if lk not in visited:
                        queue.append((lk, depth + 1))

    # Inspect any discovered GitHub orgs/repos read-only via gh api
    gh_summaries = []
    seen_gh = set()
    for gu in dag["github_targets"]:
        parts = urllib.parse.urlparse(gu).path.strip("/").split("/")
        if len(parts) == 1 and parts[0]:
            owner = parts[0]
            if ("org", owner) not in seen_gh:
                seen_gh.add(("org", owner))
                r = subprocess.run(["gh", "api", f"users/{owner}/repos?per_page=30&sort=updated"], capture_output=True, text=True, timeout=20)
                if r.returncode == 0:
                    try:
                        arr = json.loads(r.stdout)
                        gh_summaries.append(f"GitHub `{owner}` ({len(arr)} public repos): " + ", ".join(x["name"] for x in arr[:15] if isinstance(x, dict)))
                    except Exception:
                        pass
        elif len(parts) >= 2:
            slug = f"{parts[0]}/{parts[1]}"
            if ("repo", slug) not in seen_gh:
                seen_gh.add(("repo", slug))
                r = subprocess.run(["gh", "api", f"repos/{slug}"], capture_output=True, text=True, timeout=20)
                if r.returncode == 0:
                    try:
                        m = json.loads(r.stdout)
                        if m.get("private") is False:
                            gh_summaries.append(f"Repo `{slug}` (stars={m.get('stargazers_count',0)}, lang={m.get('language')}): {(m.get('description') or '')[:120]}")
                    except Exception:
                        pass

    dag_path = home / "Projects/expedition/scratch/AQUARIUSLAB_DAG.json"
    dag_path.write_text(json.dumps(dag, indent=2), encoding="utf-8")

    md = [
        f"# Portal Excavation: `{ROOT_URL}` (SOP-18 Recursive Depth-2 Snapshot)",
        "",
        f"- Pages fetched: **{len(visited)}** | GitHub targets: **{len(dag['github_targets'])}** | arXiv targets: **{len(dag['arxiv_targets'])}**",
        "",
        "## Discovered GitHub / arXiv Links",
    ]
    for g in dag["github_targets"]:
        md.append(f"- GitHub: {g}")
    for a in dag["arxiv_targets"]:
        md.append(f"- arXiv: {a}")
    if gh_summaries:
        md += ["", "## Live GitHub API Summaries"] + [f"- {s}" for s in gh_summaries]

    md += ["", "## Page Contents"]
    for u, info in dag["nodes"].items():
        md.append(f"\n### `{u}` (status={info['status']}, depth={info['depth']}, {info['text_len']} chars)")
        md.append("```text\n" + info["text_preview"] + "\n```")

    md_path = home / "Projects/expedition/scratch/DOSSIER_I_AQUARIUSLAB.md"
    md_path.write_text("\n".join(md) + "\n", encoding="utf-8")

    print(f"PAGES={len(visited)} GH={len(dag['github_targets'])} ARXIV={len(dag['arxiv_targets'])} MD_BYTES={md_path.stat().st_size}")
    root_node = dag["nodes"].get(ROOT_URL, {})
    print("ROOT_SNIPPET:", " | ".join(root_node.get("text_preview", "").splitlines()[:6])[:155])
    if dag["github_targets"]:
        print("GH_LINKS:", ", ".join(dag["github_targets"][:8])[:155])
    if dag["arxiv_targets"]:
        print("ARXIV_LINKS:", ", ".join(dag["arxiv_targets"][:8])[:155])
    if gh_summaries:
        for s in gh_summaries[:6]:
            print("GH_API:", s[:155])
    return 0

if __name__ == "__main__":
    sys.exit(main())
