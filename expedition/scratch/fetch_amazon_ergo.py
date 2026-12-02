#!/usr/bin/env python3
"""Wave-37 Portal 347 scout: Amazon-FMR/amazon-ergo + aws.amazon.com/products/ergo/.

CPU-only, metadata + small text/code files ONLY (zero weight downloads).
One HfApi() + urllib + ThreadPoolExecutor(8) pass; cycle-safe depth-2 link DAG.
Honest negatives recorded verbatim (Law-4 N0 discipline).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from urllib.error import HTTPError, URLError
from urllib.parse import urljoin, urlparse
from urllib.request import Request, urlopen

T0 = time.time()
SCRATCH = os.path.join(os.getcwd(), "scratch")
RAW_PATH = os.path.join(SCRATCH, "WAVE37_AMAZON_ERGO_RAW.json")
DAG_PATH = os.path.join(SCRATCH, "WAVE37_AMAZON_ERGO_DAG.json")
UA = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) expedition-wave37-metadata-scout",
      "Accept": "*/*"}
README_CAP = 48 * 1024
FILE_CAP = 200 * 1024
HTTP_TIMEOUT = 15

NODES: dict[str, dict] = {}
EDGES: list[list[str]] = []
VISITED: set[str] = set()


def http_get(url: str, max_bytes: int = FILE_CAP, timeout: int = HTTP_TIMEOUT) -> dict:
    req = Request(url, headers=UA)
    try:
        with urlopen(req, timeout=timeout) as r:
            data = r.read(max_bytes + 1)
            return {"url": url, "status": r.status, "final_url": r.geturl(),
                    "bytes": len(data), "truncated": len(data) > max_bytes,
                    "content": data[:max_bytes]}
    except HTTPError as e:
        return {"url": url, "status": e.code, "error": f"HTTP {e.code} {e.reason}"}
    except (URLError, TimeoutError, OSError) as e:
        return {"url": url, "status": None, "error": f"{type(e).__name__}: {e}"}
    except Exception as e:  # noqa: BLE001 - record any failure honestly
        return {"url": url, "status": None, "error": f"{type(e).__name__}: {e}"}


def http_json(url: str, max_bytes: int = 4 * 1024 * 1024) -> dict:
    r = http_get(url, max_bytes=max_bytes)
    if r.get("content"):
        try:
            r["json"] = json.loads(r["content"].decode("utf-8", "replace"))
        except (ValueError, UnicodeDecodeError) as e:
            r["error"] = f"json-parse: {e}"
        del r["content"]
    return r


class TextLinkParser(HTMLParser):
    SKIP = {"script", "style", "noscript", "svg", "head"}

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.text: list[str] = []
        self.links: list[str] = []
        self._skip = 0
        self.title = ""
        self._in_title = False

    def handle_starttag(self, tag, attrs):
        if tag in self.SKIP:
            self._skip += 1
        if tag == "title":
            self._in_title = True
        if tag == "a":
            for k, v in attrs:
                if k == "href" and v:
                    self.links.append(v)

    def handle_endtag(self, tag):
        if tag in self.SKIP and self._skip > 0:
            self._skip -= 1
        if tag == "title":
            self._in_title = False

    def handle_data(self, data):
        if self._in_title:
            self.title += data
        if self._skip == 0 and data.strip():
            self.text.append(data.strip())


def parse_page(url: str, fetched: dict) -> dict:
    out = {"url": url, "status": fetched.get("status"), "bytes": fetched.get("bytes"),
           "error": fetched.get("error"), "final_url": fetched.get("final_url")}
    content = fetched.get("content")
    if content:
        p = TextLinkParser()
        try:
            p.feed(content.decode("utf-8", "replace"))
        except Exception as e:  # noqa: BLE001
            out["parse_error"] = str(e)
        out["title"] = p.title.strip()[:300]
        text = "\n".join(p.text)
        out["text"] = text[:60_000]
        out["text_bytes"] = len(text)
        base = fetched.get("final_url") or url
        seen, links = set(), []
        for href in p.links:
            if href.startswith(("mailto:", "javascript:", "#", "tel:")):
                continue
            absu = urljoin(base, href).split("#")[0]
            if absu not in seen and absu.startswith(("http://", "https://")):
                seen.add(absu)
                links.append(absu)
        out["links"] = links
    return out


def add_node(url: str, kind: str, info: dict) -> None:
    NODES[url] = {"kind": kind, "status": info.get("status"),
                  "bytes": info.get("bytes"), "error": info.get("error"),
                  "title": info.get("title", "")}


def add_edge(parent: str, child: str) -> None:
    if parent != child and [parent, child] not in EDGES:
        EDGES.append([parent, child])


INTERESTING = re.compile(
    r"(aws\.amazon\.com|amazon\.science|arxiv\.org|github\.com|huggingface\.co"
    r"|ergo|amazon-fmr)", re.IGNORECASE)
TECH_LINK = re.compile(
    r"(arxiv\.org/(abs|pdf|html)|github\.com/[\w.-]+/[\w.-]+"
    r"|huggingface\.co/(collections|papers|[\w.-]+/[\w.-]+)"
    r"|amazon\.science/(publications|blog|code|datasets)"
    r"|aws\.amazon\.com/(blogs|products|about-aws|whats-new|solutions|developer)"
    r"|ergo)", re.IGNORECASE)


def crawl_page(url: str, kind: str, parent: str | None = None) -> dict:
    if url in VISITED:
        return {"url": url, "status": "cached"}
    VISITED.add(url)
    fetched = http_get(url, max_bytes=1_500_000)
    page = parse_page(url, fetched)
    add_node(url, kind, page)
    if parent:
        add_edge(parent, url)
    return page


def github_repo_meta(owner_repo: str) -> dict:
    base = f"https://api.github.com/repos/{owner_repo}"
    meta = http_json(base)
    out = {"repo": owner_repo, "api_status": meta.get("status"), "error": meta.get("error")}
    j = meta.get("json") or {}
    if isinstance(j, dict) and "full_name" in j:
        out.update({
            "isPrivate": j.get("private"), "license": (j.get("license") or {}).get("spdx_id"),
            "default_branch": j.get("default_branch"), "stars": j.get("stargazers_count"),
            "description": (j.get("description") or "")[:400],
            "pushed_at": j.get("pushed_at"), "archived": j.get("archived"),
        })
        br = http_json(base + "/branches?per_page=100")
        branches = [b.get("name") for b in (br.get("json") or []) if isinstance(b, dict)]
        out["branches"] = branches
        out["non_main_branches"] = [b for b in branches if b not in ("main", "master")]
        pr = http_json(base + "/pulls?state=open&per_page=30")
        out["open_prs"] = [{"number": p.get("number"), "title": (p.get("title") or "")[:200]}
                           for p in (pr.get("json") or []) if isinstance(p, dict)]
    add_node(base, "github-api", {"status": meta.get("status"), "error": meta.get("error")})
    return out


def main() -> None:
    from huggingface_hub import HfApi
    api = HfApi()
    raw: dict = {"wave": 37, "portal": 347, "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                 "guard": "CPU-only; metadata + small text/code files only; zero weight downloads",
                 "hf": {}, "web": {}, "github": {}, "negatives": []}

    # ---- Phase 1: HF org + collection enumeration (parallel) ----
    def hf_list(kind):
        fn = {"models": api.list_models, "datasets": api.list_datasets,
              "spaces": api.list_spaces}[kind]
        try:
            items = list(fn(author="Amazon-FMR", limit=200))
            return kind, [vars(i) for i in items], None
        except Exception as e:  # noqa: BLE001
            return kind, [], f"{type(e).__name__}: {e}"

    def hf_collections():
        try:
            cols = list(api.list_collections(owner="Amazon-FMR", limit=100))
            return "collections", [vars(c) for c in cols], None
        except Exception as e:  # noqa: BLE001
            return "collections", [], f"{type(e).__name__}: {e}"

    def hf_target_collection():
        res = {}
        try:
            c = api.get_collection("Amazon-FMR/amazon-ergo")
            cd = vars(c)
            cd["items"] = [vars(i) if not isinstance(i, dict) else i
                           for i in (cd.get("items") or [])]
            res["hfapi"] = cd
        except Exception as e:  # noqa: BLE001
            res["hfapi_error"] = f"{type(e).__name__}: {e}"
        res["api_url"] = http_json("https://huggingface.co/api/collections/Amazon-FMR/amazon-ergo")
        return res

    def hf_search():
        out = {}
        for label, kw in [("ergo_models", {"search": "ergo", "limit": 50}),
                          ("amazon_ergo_models", {"search": "amazon ergo", "limit": 30}),
                          ("amazon_org_ergo", {"author": "amazon", "search": "ergo", "limit": 30}),
                          ("ergo_datasets", None), ("fmr_models", {"search": "Amazon-FMR", "limit": 20})]:
            try:
                if label == "ergo_datasets":
                    out[label] = [vars(d) for d in api.list_datasets(search="ergo", limit=30)]
                else:
                    out[label] = [vars(m) for m in api.list_models(**kw)]
            except Exception as e:  # noqa: BLE001
                out[label + "_error"] = f"{type(e).__name__}: {e}"
        return out

    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(hf_list, k) for k in ("models", "datasets", "spaces")]
        futs += [ex.submit(hf_collections), ex.submit(hf_target_collection), ex.submit(hf_search),
                 ex.submit(crawl_page, "https://huggingface.co/Amazon-FMR", "hf-org-page"),
                 ex.submit(crawl_page, "https://aws.amazon.com/products/ergo/", "aws-product")]
        results = [f.result() for f in futs]
    for kind, items, err in results[:4]:
        raw["hf"][kind] = items
        if err:
            raw["hf"][kind + "_error"] = err
            raw["negatives"].append(f"HF list_{kind}(Amazon-FMR): {err}")
    raw["hf"]["target_collection"] = results[4]
    raw["hf"]["search"] = results[5]
    org_page, aws_page = results[6], results[7]

    # ---- Phase 2: per-repo deep metadata + small files ----
    repo_ids = [(m.get("id"), "model") for m in raw["hf"]["models"]]
    repo_ids += [(d.get("id"), "dataset") for d in raw["hf"]["datasets"]]
    repo_ids += [(s.get("id"), "space") for s in raw["hf"]["spaces"]]
    col = (raw["hf"]["target_collection"].get("hfapi") or {})
    for item in col.get("items", []) or []:
        rid, rtype = item.get("id"), item.get("type")
        if rid and (rid, rtype) not in repo_ids:
            repo_ids.append((rid, rtype))

    SMALL_OK = re.compile(r"^(README\.md|config\.json|generation_config\.json|tokenizer_config\.json"
                          r"|LICENSE[^/]*|[^/]+\.py|preprocessor_config\.json)$", re.IGNORECASE)

    def repo_deep(rid_rtype):
        rid, rtype = rid_rtype
        info_fn = {"model": api.model_info, "dataset": api.dataset_info,
                   "space": api.space_info}.get(rtype or "model", api.model_info)
        rec = {"id": rid, "type": rtype}
        try:
            info = info_fn(rid, files_metadata=True)
        except Exception as e:  # noqa: BLE001
            rec["error"] = f"{type(e).__name__}: {e}"
            raw["negatives"].append(f"repo_info {rid}: {rec['error']}")
            return rec
        d = vars(info)
        rec["sha"] = d.get("sha")
        rec["last_modified"] = str(d.get("last_modified"))
        rec["tags"] = d.get("tags")
        cd = d.get("card_data")
        cd = vars(cd) if cd is not None and not isinstance(cd, dict) else cd
        rec["card_data"] = cd
        rec["license"] = (cd or {}).get("license")
        sibs = d.get("siblings") or []
        rec["siblings"] = [{"rfilename": s.rfilename, "size": getattr(s, "size", None)} for s in sibs]
        rec["total_bytes"] = sum(s.get("size") or 0 for s in rec["siblings"])
        st = d.get("safetensors")
        if st:
            rec["safetensors"] = vars(st) if not isinstance(st, dict) else st
        rec["small_files"] = {}
        sha = rec["sha"] or "main"
        picked = [s["rfilename"] for s in rec["siblings"] if SMALL_OK.match(s["rfilename"])]
        py_files = [p for p in picked if p.endswith(".py")][:8]
        picked = [p for p in picked if not p.endswith(".py")] + py_files
        for fn in picked[:14]:
            url = f"https://huggingface.co/{rid}/resolve/{sha}/{fn}"
            cap = README_CAP if fn.lower() == "readme.md" else FILE_CAP
            r = http_get(url, max_bytes=cap)
            entry = {"status": r.get("status"), "bytes": r.get("bytes"),
                     "truncated": r.get("truncated"), "error": r.get("error")}
            if r.get("content"):
                txt = r["content"].decode("utf-8", "replace")
                entry["sha256"] = hashlib.sha256(r["content"]).hexdigest()
                entry["text"] = txt
            rec["small_files"][fn] = entry
            add_node(url, "hf-small-file", {"status": r.get("status"), "bytes": r.get("bytes"),
                                            "error": r.get("error")})
            add_edge(f"https://huggingface.co/{rid}", url)
        add_node(f"https://huggingface.co/{rid}", f"hf-{rtype}", {"status": 200})
        return rec

    with ThreadPoolExecutor(max_workers=8) as ex:
        raw["hf"]["repos"] = list(ex.map(repo_deep, repo_ids[:40]))

    # ---- Phase 3: AWS page depth-1 -> depth-2 crawl (cycle-safe) ----
    raw["web"]["aws_product_page"] = aws_page
    d1_urls, seen = [], set()
    for u in (aws_page.get("links") or []):
        if TECH_LINK.search(u) and u not in seen and "aws.amazon.com/products/ergo" not in u:
            seen.add(u)
            d1_urls.append(u)
    d1_urls = d1_urls[:24]
    with ThreadPoolExecutor(max_workers=8) as ex:
        d1_pages = list(ex.map(lambda u: crawl_page(u, "depth-1", aws_page["url"]), d1_urls))
    raw["web"]["depth1"] = d1_pages
    d2_urls, seen2 = [], set(VISITED)
    for pg in d1_pages:
        for u in (pg.get("links") or []):
            if TECH_LINK.search(u) and u not in seen2:
                seen2.add(u)
                d2_urls.append(u)
    d2_urls = d2_urls[:16]
    with ThreadPoolExecutor(max_workers=8) as ex:
        raw["web"]["depth2"] = list(ex.map(lambda u: crawl_page(u, "depth-2"), d2_urls))
    for pg in d1_pages:
        for u in (pg.get("links") or []):
            if u in VISITED and u != pg["url"]:
                add_edge(pg["url"], u)

    # ---- Phase 4: GitHub repos discovered anywhere (SOP-9) ----
    gh_repos, gh_seen = [], set()
    blob = json.dumps(raw["hf"].get("repos", []), default=str) + json.dumps(
        {k: v.get("text", "") for k, v in raw["web"].items() if isinstance(v, dict)},
        default=str) + \
        json.dumps([p.get("text", "") for p in d1_pages], default=str) + \
        json.dumps([p.get("text", "") for p in raw["web"]["depth2"]], default=str)
    for m in re.finditer(r"github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)", blob):
        orgr = f"{m.group(1)}/{m.group(2).rstrip('.git')}"
        if orgr.lower() not in gh_seen and not orgr.startswith(("features/", "about/", "orgs/", "topics/")):
            gh_seen.add(orgr.lower())
            gh_repos.append(orgr)
    with ThreadPoolExecutor(max_workers=8) as ex:
        raw["github"]["repos"] = list(ex.map(github_repo_meta, gh_repos[:12]))

    # ---- Fallback probes if primary targets are absent ----
    if aws_page.get("status") != 200:
        raw["negatives"].append(f"AWS product page status={aws_page.get('status')} "
                                f"error={aws_page.get('error')}")
        for alt in ("https://aws.amazon.com/ergo/", "https://www.amazon.science/search?q=ergo"):
            pg = crawl_page(alt, "fallback-probe", aws_page["url"])
            raw["web"].setdefault("fallbacks", []).append(pg)
    if not raw["hf"]["models"] and not raw["hf"]["datasets"] and not raw["hf"]["spaces"]:
        raw["negatives"].append("HF org Amazon-FMR: zero public models/datasets/spaces enumerated")

    raw["elapsed_s"] = round(time.time() - T0, 2)
    dag = {"wave": 37, "portal": 347, "nodes": NODES, "edges": EDGES,
           "n_nodes": len(NODES), "n_edges": len(EDGES),
           "cycle_safe": "visited-set dedup; edges only parent->child, no self-loops"}
    with open(RAW_PATH, "w", encoding="utf-8") as f:
        json.dump(raw, f, indent=1, default=str)
    with open(DAG_PATH, "w", encoding="utf-8") as f:
        json.dump(dag, f, indent=1, default=str)

    # ---- Compact stdout summary ----
    print(f"== WAVE-37 AMAZON-ERGO SCOUT ({raw['elapsed_s']}s) ==")
    print(f"HF Amazon-FMR: models={len(raw['hf']['models'])} datasets={len(raw['hf']['datasets'])} "
          f"spaces={len(raw['hf']['spaces'])} collections={len(raw['hf']['collections'])}")
    tc = raw["hf"]["target_collection"]
    print(f"collection Amazon-FMR/amazon-ergo: hfapi={'OK' if tc.get('hfapi') else tc.get('hfapi_error')} "
          f"api_url_status={tc['api_url'].get('status')}")
    for r in raw["hf"]["repos"]:
        st = r.get("safetensors") or {}
        params = st.get("total") if isinstance(st, dict) else None
        print(f"  REPO {r['id']} [{r.get('type')}] sha={str(r.get('sha'))[:12]} "
              f"license={r.get('license')} params={params} bytes={r.get('total_bytes')} "
              f"files={len(r.get('siblings', []))} small={len(r.get('small_files', {}))} "
              f"err={r.get('error')}")
    print(f"AWS page: status={aws_page.get('status')} title={aws_page.get('title')!r} "
          f"text_bytes={aws_page.get('text_bytes')} links={len(aws_page.get('links') or [])}")
    print(f"crawl: depth1={len(d1_pages)} depth2={len(raw['web']['depth2'])} "
          f"DAG={len(NODES)}N/{len(EDGES)}E github_repos={len(raw['github']['repos'])}")
    for g in raw["github"]["repos"]:
        print(f"  GH {g['repo']}: status={g.get('api_status')} private={g.get('isPrivate')} "
              f"license={g.get('license')} branches={len(g.get('branches') or [])} "
              f"open_prs={len(g.get('open_prs') or [])}")
    s = raw["hf"]["search"]
    print(f"search ergo: models={len(s.get('ergo_models', []))} "
          f"amazon-org={len(s.get('amazon_org_ergo', []))} datasets={len(s.get('ergo_datasets', []))}")
    for m in (s.get("ergo_models") or [])[:12]:
        print(f"    hit: {m.get('id')}")
    print("NEGATIVES:")
    for n in raw["negatives"]:
        print(f"  - {n}")
    print(f"RAW -> scratch/WAVE37_AMAZON_ERGO_RAW.json  DAG -> scratch/WAVE37_AMAZON_ERGO_DAG.json")


if __name__ == "__main__":
    main()
