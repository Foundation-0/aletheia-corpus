#!/usr/bin/env python3
import json
import os
import re
import subprocess
import time
import urllib.request
import urllib.error
from html.parser import HTMLParser
from pathlib import Path

RAW = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b/raw")
CRAWL4 = RAW / "crawl4"
CRAWL4.mkdir(parents=True, exist_ok=True)


class LinkExtractor(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.title = ""
        self._in_title = False
        self._text = []
        self._skip = 0

    def handle_starttag(self, tag, attrs):
        t = tag.lower()
        if t in ("script", "style", "noscript"):
            self._skip += 1
        if t == "title":
            self._in_title = True
        if t == "a":
            for k, v in attrs:
                if k == "href" and v:
                    self.links.append(v)

    def handle_endtag(self, tag):
        t = tag.lower()
        if t in ("script", "style", "noscript") and self._skip > 0:
            self._skip -= 1
        if t == "title":
            self._in_title = False

    def handle_data(self, data):
        if self._in_title:
            self.title += data
        if self._skip == 0:
            s = data.strip()
            if s:
                self._text.append(s)

    def text(self):
        return "\n".join(self._text)


def gh_api(ep):
    p = subprocess.run(["gh", "api", ep], capture_output=True, text=True)
    if p.returncode != 0:
        return {"error": p.stderr.strip(), "ep": ep}
    try:
        return json.loads(p.stdout)
    except Exception:
        return {"raw": p.stdout[:2000], "ep": ep}


def gh_file_text(owner_repo, path, ref="HEAD"):
    import base64
    res = gh_api(f"repos/{owner_repo}/contents/{path}?ref={ref}")
    if isinstance(res, dict) and "content" in res:
        return base64.b64decode(res["content"]).decode("utf-8", errors="replace")
    return json.dumps(res)


def fetch_url(url, timeout=20):
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "Mozilla/5.0 (compatible; ExpeditionScout/1.0)"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            body = r.read()
            ct = r.headers.get("Content-Type", "")
            return {"url": url, "final_url": r.geturl(), "status": r.status, "content_type": ct, "bytes": len(body), "body": body}
    except urllib.error.HTTPError as e:
        return {"url": url, "status": e.code, "error": str(e), "bytes": 0, "body": b""}
    except Exception as e:
        return {"url": url, "status": None, "error": str(e), "bytes": 0, "body": b""}


def run_hf(args):
    p = subprocess.run(["hf"] + args, capture_output=True, text=True)
    if p.returncode != 0:
        return {"error": p.stderr.strip(), "args": args}
    try:
        return json.loads(p.stdout)
    except Exception:
        return p.stdout


def main():
    out = {}

    # 1. Analyze gh_graphql_portfolios.json for hidden gems (branches, PRs, wenhaochai/labs-molt)
    gql = json.loads((RAW / "gh_graphql_portfolios.json").read_text())
    interesting_repos = {}
    for owner in ("hustvl", "Shiweiliuiiiiiii", "wenhaochai"):
        repos = gql[owner]
        summary = []
        for r in repos:
            n = r["nameWithOwner"]
            def_b = (r.get("defaultBranchRef") or {}).get("name")
            branches = [b["name"] for b in (r.get("refs") or {}).get("nodes", [])]
            non_def = [b for b in branches if b != def_b]
            open_prs = (r.get("openPRs") or {}).get("nodes", [])
            closed_prs_cnt = (r.get("closedPRs") or {}).get("totalCount", 0)
            issues_cnt = (r.get("issues") or {}).get("totalCount", 0)
            if non_def or open_prs or closed_prs_cnt or issues_cnt or r["name"] in ("MoLT", "MoDA", "labs-molt", "marin-pli", "AgenticPPL", "meanflow", "Frontier-CS", "DepthBench", "fp4llmt", "In-Time-Over-Parameterization", "Sparse_Topology_Distance", "CoE", "shiweiliuiiiiiii.github.io"):
                summary.append({
                    "repo": n,
                    "default_branch": def_b,
                    "non_default_branches": non_def,
                    "open_prs": [{"num": p.get("number"), "title": p.get("title"), "author": (p.get("author") or {}).get("login")} for p in open_prs],
                    "closed_prs_total": closed_prs_cnt,
                    "issues_total": issues_cnt,
                    "pushedAt": r.get("pushedAt"),
                    "stars": r.get("stargazerCount"),
                    "isFork": r.get("isFork"),
                    "license": (r.get("licenseInfo") or {}).get("spdxId"),
                    "desc": r.get("description"),
                })
        interesting_repos[owner] = summary
    out["gql_highlights"] = interesting_repos

    # Check wenhaochai/labs-molt exact default branch / info
    out["labs_molt_meta"] = gh_api("repos/wenhaochai/labs-molt")
    def_lm = out["labs_molt_meta"].get("default_branch", "main") if isinstance(out["labs_molt_meta"], dict) else "main"
    out["labs_molt_branches"] = gh_api("repos/wenhaochai/labs-molt/branches")
    out["labs_molt_tree"] = gh_api(f"repos/wenhaochai/labs-molt/git/trees/{def_lm}?recursive=1")

    # Check Shiweiliuiiiiiii/Sparse_Topology_Distance actual code
    out["sparse_topology_distance_py"] = gh_file_text("Shiweiliuiiiiiii/Sparse_Topology_Distance", "sparse_topology_distance.py")

    # Check Shiweiliuiiiiiii/fp4llmt custom_fp4 branch vs main
    out["fp4llmt_custom_fp4_cmp"] = gh_api("repos/Shiweiliuiiiiiii/fp4llmt/compare/main...custom_fp4")

    # Check Shiweiliuiiiiiii/DepthBench branches diff summary
    db_cmp = {}
    for br in ["yangyi_mhc_init_gap8_pr", "yangyi_moda_cleanup_pr_v2", "keel-david-new", "experiments-attnres-david", "rwkv", "moe_dev_clean", "attnres"]:
        c = gh_api(f"repos/Shiweiliuiiiiiii/DepthBench/compare/main...{br}")
        if isinstance(c, dict) and "commits" in c:
            db_cmp[br] = {
                "ahead_by": c.get("ahead_by"),
                "behind_by": c.get("behind_by"),
                "commits": [x["commit"]["message"].splitlines()[0] for x in c.get("commits", [])[-10:]],
                "files": [f["filename"] for f in c.get("files", [])[:30]],
            }
        else:
            db_cmp[br] = c
    out["depthbench_branches"] = db_cmp

    # Check shiweiliuiiiiiii.github.io codex/add-research-blog vs master
    out["shiwei_site_codex_cmp"] = gh_api("repos/Shiweiliuiiiiiii/shiweiliuiiiiiii.github.io/compare/master...codex/add-research-blog")
    if isinstance(out["shiwei_site_codex_cmp"], dict) and "files" in out["shiwei_site_codex_cmp"]:
        out["shiwei_site_codex_cmp"] = {
            "ahead_by": out["shiwei_site_codex_cmp"].get("ahead_by"),
            "commits": [x["commit"]["message"] for x in out["shiwei_site_codex_cmp"].get("commits", [])],
            "files": [f["filename"] for f in out["shiwei_site_codex_cmp"].get("files", [])],
        }

    # Check Shiweiliuiiiiiii/CoE branches
    out["coe_branches"] = gh_api("repos/Shiweiliuiiiiiii/CoE/branches")
    out["coe_readme"] = gh_file_text("Shiweiliuiiiiiii/CoE", "README.md")

    # Check pixeli99/InfiLoop + infiloop-infer + loom
    out["infiloop_model_py"] = gh_file_text("pixeli99/InfiLoop", "sudoku/model.py")
    out["infiloop_run_py"] = gh_file_text("pixeli99/InfiLoop", "sudoku/run.py")
    out["infiloop_infer_meta"] = {
        "branches": gh_api("repos/pixeli99/infiloop-infer/branches"),
        "prs": gh_api("repos/pixeli99/infiloop-infer/pulls?state=all"),
        "tree": [x["path"] for x in gh_api("repos/pixeli99/infiloop-infer/git/trees/HEAD?recursive=1").get("tree", [])[:80]],
        "readme": gh_file_text("pixeli99/infiloop-infer", "README.md")[:6000],
    }
    out["loom_meta"] = {
        "branches": gh_api("repos/pixeli99/loom/branches"),
        "prs": gh_api("repos/pixeli99/loom/pulls?state=all"),
        "loop_yaml": gh_file_text("pixeli99/loom", "config/arch/net/looped_transformer.yaml"),
    }
    # Check loom model file paths
    loom_tree = gh_api("repos/pixeli99/loom/git/trees/HEAD?recursive=1").get("tree", [])
    out["loom_py_files"] = [x["path"] for x in loom_tree if x["path"].endswith(".py")]

    # Check Superone77/FlashLoop
    fl_tree = gh_api("repos/Superone77/FlashLoop/git/trees/HEAD?recursive=1")
    out["flashloop_meta"] = {
        "branches": gh_api("repos/Superone77/FlashLoop/branches"),
        "prs": gh_api("repos/Superone77/FlashLoop/pulls?state=all"),
        "files": [x["path"] for x in fl_tree.get("tree", [])[:120]],
        "readme": gh_file_text("Superone77/FlashLoop", "README.md")[:8000],
    }

    # Check duterscmy/llm-merge-loop + Conzel/super-outlier-dlm + pUmpKin-Co/SparsityAndCoD
    out["llm_merge_loop"] = {
        "branches": gh_api("repos/duterscmy/llm-merge-loop/branches"),
        "files": [x["path"] for x in gh_api("repos/duterscmy/llm-merge-loop/git/trees/HEAD?recursive=1").get("tree", [])[:60]],
        "readme": gh_file_text("duterscmy/llm-merge-loop", "README.md")[:5000],
    }
    out["super_outlier_dlm"] = {
        "branches": gh_api("repos/Conzel/super-outlier-dlm/branches"),
        "files": [x["path"] for x in gh_api("repos/Conzel/super-outlier-dlm/git/trees/HEAD?recursive=1").get("tree", [])[:60]],
        "readme": gh_file_text("Conzel/super-outlier-dlm", "README.md")[:5000],
    }

    # Check AgenticPPL core python files + Frontier-CS loop branch + marin-pli + meanflow loopdit branch
    out["agenticppl_code"] = {
        "measure.py": gh_file_text("wenhaochai/AgenticPPL", "agenticppl/measure.py"),
        "data.py": gh_file_text("wenhaochai/AgenticPPL", "agenticppl/data.py"),
        "prs": gh_api("repos/wenhaochai/AgenticPPL/pulls?state=all"),
        "branches": gh_api("repos/wenhaochai/AgenticPPL/branches"),
    }
    out["frontier_cs_loop_cmp"] = gh_api("repos/wenhaochai/Frontier-CS/compare/main...codex/number-loop-scoring")
    if isinstance(out["frontier_cs_loop_cmp"], dict) and "commits" in out["frontier_cs_loop_cmp"]:
        out["frontier_cs_loop_cmp"] = {
            "ahead_by": out["frontier_cs_loop_cmp"].get("ahead_by"),
            "commits": [x["commit"]["message"].splitlines()[0] for x in out["frontier_cs_loop_cmp"].get("commits", [])],
            "files": [f["filename"] for f in out["frontier_cs_loop_cmp"].get("files", [])[:30]],
        }
    out["meanflow_loopdit_cmp"] = gh_api("repos/wenhaochai/meanflow/compare/main...loopdit-record")
    if isinstance(out["meanflow_loopdit_cmp"], dict) and "commits" in out["meanflow_loopdit_cmp"]:
        out["meanflow_loopdit_cmp"] = {
            "ahead_by": out["meanflow_loopdit_cmp"].get("ahead_by"),
            "commits": [x["commit"]["message"].splitlines()[0] for x in out["meanflow_loopdit_cmp"].get("commits", [])],
            "files": [f["filename"] for f in out["meanflow_loopdit_cmp"].get("files", [])[:30]],
        }
    out["marin_pli_branches"] = gh_api("repos/wenhaochai/marin-pli/branches")

    # Check MoDA repo BlaGPT diff / README vs MoLT
    out["moda_prs"] = gh_api("repos/hustvl/MoDA/pulls?state=all")
    out["moda_branches"] = gh_api("repos/hustvl/MoDA/branches")

    # 2. Hugging Face details + model/dataset cards
    hf_targets_models = [
        "Shiweiliuiiiiiii/InfiLoop-150M-20B-Cosine",
        "Shiweiliuiiiiiii/InfiLoop-400M-30B-Cosine",
        "Shiweiliuiiiiiii/InfiLoop-700M-50B-Cosine",
        "Shiweiliuiiiiiii/SAVER-2B",
        "Shiweiliuiiiiiii/SAVER-0.8B",
        "pengxiang/InfiLoop-Sudoku",
        "pengxiang/LNS_1B",
        "quandao10/looptrans-looped_5x4_base_norm_first",
        "quandao10/looptrans-looped_5x4_infiloop",
        "quandao10/looptrans-looped_5x4_ldit_infiloop",
        "quandao10/looptrans-looped_5x4_loopdit",
        "wchai/Qwen3-30B-A3B-RL-MultiTurn-Coder",
    ]
    hf_targets_datasets = [
        "wchai/AgenticPPL",
        "wchai/govreport-longppl-keytokens",
        "wchai/flint-frontier-cs-rollouts",
        "wchai/capability-removal-traces",
        "wchai/gpic-ladder",
        "wchai/cap_strange",
        "Lego-X/Terminal-Lego-Traj-8k",
        "few-sh/terminal-wrench",
        "Rain729/DepthBench",
        "YangyiH/DepthBench-FineWeb-Edu-100BT-tokenized",
        "hustvl/GSEval",
    ]
    hf_cards = {"models": {}, "datasets": {}}
    for m in hf_targets_models:
        info = run_hf(["models", "info", m, "--format", "json"])
        card_url = f"https://huggingface.co/{m}/raw/main/README.md"
        card = fetch_url(card_url)
        hf_cards["models"][m] = {
            "info": info if isinstance(info, dict) else str(info)[:1000],
            "readme_status": card["status"],
            "readme": card["body"].decode("utf-8", errors="replace")[:4000] if card["status"] == 200 else None,
        }
    for d in hf_targets_datasets:
        info = run_hf(["datasets", "info", d, "--format", "json"])
        card_url = f"https://huggingface.co/datasets/{d}/raw/main/README.md"
        card = fetch_url(card_url)
        hf_cards["datasets"][d] = {
            "info": info if isinstance(info, dict) else str(info)[:1000],
            "readme_status": card["status"],
            "readme": card["body"].decode("utf-8", errors="replace")[:4000] if card["status"] == 200 else None,
        }
    # Also check newly searched HF models for Looped / MoLT / InfiLoop / DepthBench / AgenticPPL
    hf_cards["searches"] = {
        "MoLT": run_hf(["models", "ls", "--search", "MoLT", "--limit", "15", "--format", "json"]),
        "LOOM": run_hf(["models", "ls", "--search", "LOOM", "--limit", "15", "--format", "json"]),
        "FlashLoop": run_hf(["models", "ls", "--search", "FlashLoop", "--limit", "15", "--format", "json"]),
        "DepthBench": run_hf(["models", "ls", "--search", "DepthBench", "--limit", "15", "--format", "json"]),
    }
    out["hf_cards"] = hf_cards

    # 3. Depth-3 -> Depth-4 link discovery across newly crawled depth-3 HTML/text
    d3 = json.loads((RAW / "crawl_depth3.json").read_text())
    seen = set()
    for fname in ("crawl_depth1.json", "crawl_depth2.json", "crawl_depth3.json"):
        data = json.loads((RAW / fname).read_text())
        if isinstance(data, list):
            for x in data:
                if "url" in x:
                    seen.add(x["url"].rstrip("/"))
        elif isinstance(data, dict):
            for x in data.values():
                if isinstance(x, dict) and "url" in x:
                    seen.add(x["url"].rstrip("/"))

    d4_candidates = []
    for extra in (
        "https://lh-zhu.github.io/The-Second-Half-of-Model-Architecture/",
        "https://superone77.github.io/FlashLoop/",
        "https://pixeli99.github.io/",
        "https://duterscmy.github.io/",
        "https://keyu-wang-2002.github.io/",
        "https://wenhaochai.com/exps/rl-scaling.html",
    ):
        norm_e = extra.rstrip("/")
        if norm_e not in seen:
            d4_candidates.append(("explicit_depth3_target", norm_e))

    for item in d3:
        src = item.get("url", "")
        for raw_lnk in item.get("links", []):
            lnk = raw_lnk[1] if isinstance(raw_lnk, list) and len(raw_lnk) >= 2 else raw_lnk
            if not isinstance(lnk, str):
                continue
            norm = lnk.split("#")[0].rstrip("/")
            if norm in seen or not norm.startswith("http"):
                continue
            low = norm.lower()
            # Keep relevant project pages, blogs, github repos, huggingface links discovered at depth-3
            if any(k in low for k in (
                "github.com/", "huggingface.co/", "infiloop", "flashloop", "depthbench",
                "loom", "molt", "moda", "attnres", "agenticppl", "wenhaochai.com", "shiweiliu",
                "pixeli99", "superone77", "pengxiang", "keyu-wang", "luuyin", "lh-zhu.github.io"
            )):
                if not any(bad in low for bad in ("/issues/", "/pull/", "/commit/", "/stargazers", "/forks", ".png", ".jpg", ".gif", ".pdf")):
                    d4_candidates.append((src, norm))

    # Deduplicate preserving order
    d4_map = {}
    for src, tgt in d4_candidates:
        d4_map.setdefault(tgt, []).append(src)
    d4_urls = list(d4_map.keys())[:40]
    d4_results = []
    for u in d4_urls:
        res = fetch_url(u)
        rec = {
            "url": u,
            "sources": d4_map[u],
            "status": res["status"],
            "final_url": res.get("final_url"),
            "bytes": res["bytes"],
            "error": res.get("error"),
        }
        if res["status"] == 200 and b"<html" in res["body"][:2000].lower():
            p = LinkExtractor()
            try:
                p.feed(res["body"].decode("utf-8", errors="replace"))
                rec["title"] = p.title.strip()
                txt = p.text()
                rec["text_len"] = len(txt)
                slug = re.sub(r"[^a-zA-Z0-9._-]+", "_", u)[:120]
                (CRAWL4 / f"{slug}.txt").write_text(txt)
                rec["text_file"] = str(CRAWL4 / f"{slug}.txt")
                rec["out_links_count"] = len(p.links)
            except Exception as e:
                rec["parse_err"] = str(e)
        d4_results.append(rec)
        time.sleep(0.1)

    (RAW / "crawl_depth4.json").write_text(json.dumps(d4_results, indent=2))
    (RAW / "sop9_hf_targeted.json").write_text(json.dumps(out, indent=2))
    print(f"DONE: depth4={len(d4_results)}, infiloop_model={len(out['infiloop_model_py'])}, std_py={len(out['sparse_topology_distance_py'])}")


if __name__ == "__main__":
    main()
