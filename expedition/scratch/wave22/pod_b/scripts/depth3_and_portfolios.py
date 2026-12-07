#!/usr/bin/env python3
import base64
import json
import os
import re
import subprocess
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from html.parser import HTMLParser
from urllib.parse import urljoin

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b"
RAW = os.path.join(BASE, "raw")
CRAWL3 = os.path.join(RAW, "crawl3")
os.makedirs(CRAWL3, exist_ok=True)


class LinkTextParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links, self.text = [], []
        self.in_a, self.href, self.atxt, self.skip, self.in_t, self.title = False, None, [], False, False, ""

    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        if tag in ("script", "style"):
            self.skip = True
        if tag == "title":
            self.in_t = True
        if tag == "a" and "href" in d:
            self.in_a, self.href, self.atxt = True, d["href"], []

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


def fetch_url(url, timeout=20):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (compatible; ExpeditionScout/1.0)"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return {"url": url, "final_url": r.geturl(), "status": r.status, "ct": r.headers.get("Content-Type", ""), "raw": r.read()}


def gh_api(ep):
    r = subprocess.run(["gh", "api", "--paginate", ep], capture_output=True, text=True)
    if r.returncode != 0:
        return {"error": r.stderr.strip(), "ep": ep}
    s = r.stdout.strip()
    if not s:
        return []
    try:
        return json.loads(s)
    except Exception:
        out, dec, idx = [], json.JSONDecoder(), 0
        while idx < len(s):
            obj, end = dec.raw_decode(s, idx)
            out.extend(obj) if isinstance(obj, list) else out.append(obj)
            idx = end
            while idx < len(s) and s[idx].isspace():
                idx += 1
        return out


def gh_graphql_user(login, is_org=False):
    kind = "organization" if is_org else "user"
    q = f'''{{
      {kind}(login: "{login}") {{
        login
        name
        url
        repositories(first: 40, privacy: PUBLIC, orderBy: {{field: PUSHED_AT, direction: DESC}}) {{
          totalCount
          nodes {{
            name nameWithOwner description url isFork pushedAt stargazerCount
            primaryLanguage {{ name }} licenseInfo {{ spdxId }} defaultBranchRef {{ name }}
            refs(refPrefix: "refs/heads/", first: 20) {{ totalCount nodes {{ name }} }}
            openPRs: pullRequests(states: [OPEN], first: 10) {{ totalCount nodes {{ number title url }} }}
          }}
        }}
      }}
    }}'''
    r = subprocess.run(["gh", "api", "graphql", "-f", f"query={q}"], capture_output=True, text=True)
    if r.returncode != 0:
        return {"login": login, "error": r.stderr.strip()}
    try:
        return json.loads(r.stdout)
    except Exception as e:
        return {"login": login, "error": str(e)}


def run_hf(args):
    r = subprocess.run(["hf"] + args + ["--format", "json"], capture_output=True, text=True)
    if r.returncode != 0:
        return {"error": r.stderr.strip()}
    try:
        return json.loads(r.stdout)
    except Exception:
        return {"raw": r.stdout}


def crawl_depth3_papers():
    urls = [
        "https://arxiv.org/html/2610.01153v1",  # LOOM
        "https://arxiv.org/html/2610.11570v2",  # InfiLoop
        "https://arxiv.org/html/2609.29812v2",  # FlashLoop
        "https://arxiv.org/html/2609.32534v1",  # DepthBench
        "https://arxiv.org/abs/2603.15031",
        "https://arxiv.org/html/2603.15031v1",  # AttnRes
        "https://arxiv.org/html/2502.05795v6",  # Curse of Depth
        "https://arxiv.org/abs/2603.15619",
        "https://arxiv.org/html/2603.15619v1",  # MoDA
        "https://arxiv.org/html/2605.06366v2",  # super-outlier-dlm
        "https://arxiv.org/html/2603.15389v2",  # SparsityAndCoD
        "https://arxiv.org/html/2510.22228v2",  # Layer pruning harms inference scaling
        "https://arxiv.org/html/2606.04980v1",  # AlphaQ
        "https://arxiv.org/html/2602.23225v2",  # NAP
        "https://arxiv.org/html/2412.13795v2",  # MixLN
        "https://arxiv.org/html/2610.30014v1",  # Agent Behavior Maps
        "https://arxiv.org/html/2410.23771v5",  # LongPPL
        "https://arxiv.org/html/2605.18607v1",
        "https://arxiv.org/html/2509.21013v4",
        "https://arxiv.org/html/2609.01343v1",  # SMELT
        "https://arxiv.org/html/2611.06835v1",  # LooM encoder-decoder
        "https://arxiv.org/html/2609.32534",
        "https://lh-zhu.github.io/",
        "https://xwcv.github.io/",
        "https://pumpkin-co.github.io/SparsityAndCoD/",
    ]

    def work(u):
        try:
            res = fetch_url(u, timeout=25)
            p = LinkTextParser()
            p.feed(res["raw"].decode("utf-8", errors="replace"))
            links = [(t, urljoin(res["final_url"], h)) for t, h in p.links]
            clean = re.sub(r"\n{3,}", "\n\n", "".join(p.text)).strip()
            slug = re.sub(r"[^a-zA-Z0-9._-]+", "_", u)[:120]
            open(os.path.join(CRAWL3, f"{slug}.txt"), "w").write(clean)
            return {"url": u, "final_url": res["final_url"], "status": res["status"], "title": p.title.strip(), "text_len": len(clean), "links": links, "slug": slug}
        except Exception as e:
            return {"url": u, "error": str(e)}

    with ThreadPoolExecutor(max_workers=10) as ex:
        res = list(ex.map(work, urls))
    open(os.path.join(RAW, "crawl_depth3.json"), "w").write(json.dumps(res, indent=2))
    print("=== Depth-3 Core Papers & Pages ===")
    for r in res:
        if "error" in r:
            print("  ERR", r["url"], r["error"])
        else:
            print(f"  OK {r['url']} | {r['title'][:55]} | len={r['text_len']} | links={len(r['links'])}")


def scan_coauthor_portfolios():
    gh_users = [
        ("pixeli99", False),
        ("hed-ucas", False),
        ("Conzel", False),
        ("pUmpKin-Co", False),
        ("keyu-wang-2002", False),
        ("luuyin", False),
        ("TianjinYellow", False),
        ("lmsdss", False),
        ("dandingsky", False),
        ("duterscmy", False),
        ("Guinan-Su", False),
        ("zihanghliu", False),
        ("Superone77", False),
        ("lh-zhu", False),
        ("xwcv", False),
        ("jinze1994", False),
        ("Unrealluver", False),
        ("rese1f", False),
        ("VITA-Group", True),
    ]
    with ThreadPoolExecutor(max_workers=6) as ex:
        gh_res = list(ex.map(lambda x: (x[0], gh_graphql_user(x[0], x[1])), gh_users))
    gh_map = {k: v for k, v in gh_res}
    open(os.path.join(RAW, "gh_coauthor_portfolios.json"), "w").write(json.dumps(gh_map, indent=2))
    print("\n=== Coauthor GitHub Portfolios ===")
    for k, v in gh_res:
        data = v.get("data", {}) if isinstance(v, dict) else {}
        node = data.get("user") or data.get("organization")
        if not node:
            print(f"  {k}: {str(v)[:140]}")
            continue
        repos = node["repositories"]["nodes"]
        non_forks = [r["name"] for r in repos if not r["isFork"]][:10]
        print(f"  {k}: total={node['repositories']['totalCount']} | top_non_fork={non_forks}")

    # HF authors scan
    hf_authors = ["pengxiang", "quandao10", "Rain729", "YangyiH", "Conzel", "pUmpKin-Co", "luuyin", "hed-ucas", "lh-zhu", "Unrealluver", "pixeli99", "TianjinYellow", "lmsdss", "Guinan-Su", "VITA-Group"]
    hf_map = {}
    for a in hf_authors:
        m = run_hf(["models", "list", "--author", a, "--limit", "50"])
        d = run_hf(["datasets", "list", "--author", a, "--limit", "50"])
        s = run_hf(["spaces", "list", "--author", a, "--limit", "50"])
        hf_map[a] = {"models": m, "datasets": d, "spaces": s}
        mc = len(m) if isinstance(m, list) else 0
        dc = len(d) if isinstance(d, list) else 0
        sc = len(s) if isinstance(s, list) else 0
        if mc or dc or sc:
            mids = [x["id"] for x in m[:8]] if isinstance(m, list) else []
            dids = [x["id"] for x in d[:8]] if isinstance(d, list) else []
            print(f"  HF {a}: models={mc} {mids} | datasets={dc} {dids} | spaces={sc}")
    open(os.path.join(RAW, "hf_coauthor_portfolios.json"), "w").write(json.dumps(hf_map, indent=2))


def inspect_specific_repos():
    # Inspect fp4llmt PRs, Shiwei key repos, wenhaochai repos, hustvl/MoDA, InfiLoop, LOOM
    specs = {
        "fp4llmt_prs": "repos/Shiweiliuiiiiiii/fp4llmt/pulls?state=all&per_page=100",
        "fp4llmt_tree": "repos/Shiweiliuiiiiiii/fp4llmt/git/trees/main?recursive=1",
        "std_readme": "repos/Shiweiliuiiiiiii/Sparse_Topology_Distance/readme",
        "std_tree": "repos/Shiweiliuiiiiiii/Sparse_Topology_Distance/git/trees/master?recursive=1",
        "itop_readme": "repos/Shiweiliuiiiiiii/In-Time-Over-Parameterization/readme",
        "srnn_readme": "repos/Shiweiliuiiiiiii/Selfish-RNN/readme",
        "mixln_readme": "repos/Shiweiliuiiiiiii/MIXLN/readme",
        "llmobs_readme": "repos/Shiweiliuiiiiiii/LLM_Observation/readme",
        "moeum_readme": "repos/Shiweiliuiiiiiii/MOE_UM/readme",
        "agenticppl_tree": "repos/wenhaochai/AgenticPPL/git/trees/main?recursive=1",
        "agenticppl_readme": "repos/wenhaochai/AgenticPPL/readme",
        "labsmolt_tree": "repos/wenhaochai/labs-molt/git/trees/main?recursive=1",
        "marinpli_tree": "repos/wenhaochai/marin-pli/git/trees/main?recursive=1",
        "moda_tree": "repos/hustvl/MoDA/git/trees/main?recursive=1",
        "moda_readme": "repos/hustvl/MoDA/readme",
        "infiloop_tree": "repos/pixeli99/InfiLoop/git/trees/main?recursive=1",
        "infiloop_readme": "repos/pixeli99/InfiLoop/readme",
        "loom_tree": "repos/hed-ucas/LOOM/git/trees/main?recursive=1",
        "loom_readme": "repos/hed-ucas/LOOM/readme",
    }
    out = {}
    for k, ep in specs.items():
        out[k] = gh_api(ep)
    open(os.path.join(RAW, "gh_specific_repos.json"), "w").write(json.dumps(out, indent=2))
    print("\n=== Specific Repo Trees/PRs ===")
    for k, v in out.items():
        if "prs" in k and isinstance(v, list):
            print(f"  {k}: {len(v)} PRs -> {[(p['number'], p['state'], p['title'][:50]) for p in v]}")
        elif "tree" in k and isinstance(v, dict) and "tree" in v:
            print(f"  {k}: {len(v['tree'])} files -> {[x['path'] for x in v['tree'][:20]]}")
        elif "readme" in k and isinstance(v, dict) and "content" in v:
            txt = base64.b64decode(v["content"]).decode("utf-8", errors="replace")
            open(os.path.join(CRAWL3, f"gh_readme_{k}.md"), "w").write(txt)
            print(f"  {k}: {len(txt)} chars")
        else:
            print(f"  {k}: {str(v)[:120]}")


if __name__ == "__main__":
    crawl_depth3_papers()
    scan_coauthor_portfolios()
    inspect_specific_repos()
