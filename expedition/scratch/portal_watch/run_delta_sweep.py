#!/usr/bin/env python3
"""Delta sweep for formal-conjectures & atlas-lean. Usage: python3 -I -B run_delta_sweep.py"""
import json, subprocess, sys, re
from datetime import datetime, timezone

BASE = "2026-12-22T19:59:15Z"  # last full-sweep timestamp from existing watermark
NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
REPOS = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}
TARGETS = [151,195,243,273,311,361,600,616,628,642,644,686,1056,1082]
PILLARS = ["bell number","54767","touchard","fuss-catalan","fuss catalan","supercongruence",
 "600-cell","600 cell","h4","spherical design","kissing number","leech","e8","lattice","banaszczyk",
 "discrete gaussian","schur complement","effective resistance","strassen","matrix multiplication",
 "tensor rank","kerr","penrose","hawking","krawtchouk","delsarte","trifference","cerny","černý",
 "discrete harmonic","fejer","féjer","riesz","farey","stern-brocot","stern brocot","dedekind",
 "continued fraction","ramsey","hypergraph","transversal","kneser"]

def gh(*args):
    r = subprocess.run(["gh","api",*args], capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        return {"__error__": r.stderr[:300]}
    return json.loads(r.stdout)

def search(q, per_page=100, pages=1):
    out, total = [], None
    for p in range(1, pages+1):
        d = gh("-X","GET","search/issues","-f",f"q={q}","-f","sort=updated","-f","order=desc",
               "-f",f"per_page={per_page}","-f",f"page={p}")
        if "__error__" in d: return d, total
        total = d.get("total_count")
        out.extend(d.get("items",[]))
        if len(out) >= total or not d.get("items"): break
    return out, total

def pr_num(item): return item.get("number")
def pr_title(item): return item.get("title","")
def pr_author(item): return (item.get("user") or {}).get("login","")
def pr_labels(item): return [l["name"] for l in item.get("labels",[])]

def scan(text):
    text_l = text.lower()
    hits_t = [n for n in TARGETS if re.search(rf"#\s*{n}\b", text) or re.search(rf"\b(conjecture|problem|target|erdos|erdős)\s*(number\s*)?{n}\b", text_l)]
    hits_p = [p for p in PILLARS if p in text_l]
    return hits_t, hits_p

data = {"baseline": BASE, "generated": NOW, "repos": {}}
for key, repo in REPOS.items():
    print(f"=== {repo} ===", file=sys.stderr)
    # 1. commits on main since baseline
    commits = gh("-X","GET",f"repos/{repo}/commits","-f","sha=main","-f",f"since={BASE}","-f","per_page=40")
    if isinstance(commits, dict): commits = commits.get("__error__") or []
    clist = []
    for c in commits[:40]:
        msg = c["commit"]["message"]
        clist.append({"sha": c["sha"][:12], "author": (c["commit"]["author"] or {}).get("name",""),
                      "date": c["commit"]["author"]["date"], "message": msg.split("\n")[0][:200],
                      "refs": re.findall(r"#\d+", msg), "targets": scan(msg)[0], "pillars": scan(msg)[1]})
    # 2. merged PRs since baseline
    latest_sha = clist[0]["sha"] if clist else None
    if not latest_sha:  # record latest main SHA even when quiet
        latest = gh("-X","GET",f"repos/{repo}/commits","-f","per_page=1")
        if isinstance(latest, list) and latest:
            latest_sha = latest[0]["sha"][:12]
    merged, _ = search(f"repo:{repo} is:pr is:merged merged:>={BASE}", 100, 1)
    if isinstance(merged, dict): merged = []
    mlist = []
    for it in merged:
        pr = it.get("pull_request",{})
        ma = pr.get("merged_at","")
        if ma and ma >= BASE:
            t = pr_title(it)
            mlist.append({"number": pr_num(it), "title": t[:150], "author": pr_author(it),
                          "merged_at": ma, "labels": pr_labels(it), "targets": scan(t)[0], "pillars": scan(t)[1]})
    mlist.sort(key=lambda x: x["merged_at"], reverse=True)
    mlist = mlist[:40]
    # 3. open PRs updated since baseline
    per_page = 100
    pages = 1 if key == "fc" else 2
    opened, total_open = search(f"repo:{repo} is:pr is:open updated:>={BASE}", per_page, pages)
    if isinstance(opened, dict): opened, total_open = [], None
    # total open PR count (all, regardless of update)
    _, total_open_all = search(f"repo:{repo} is:pr is:open", 1, 1)
    olist = []
    for it in opened:
        t = pr_title(it)
        olist.append({"number": pr_num(it), "title": t[:150], "author": pr_author(it),
                      "created_at": it.get("created_at"), "updated_at": it.get("updated_at"),
                      "labels": pr_labels(it), "targets": scan(t)[0], "pillars": scan(t)[1]})
    olist.sort(key=lambda x: x["updated_at"] or "", reverse=True)
    data["repos"][key] = {"repo": repo, "commits": clist, "latest_main_sha": latest_sha,
                          "merged": mlist, "open_updated": olist,
                          "total_open_prs": total_open_all}
    print(f"  commits={len(clist)} merged={len(mlist)} open_updated={len(olist)} total_open={total_open_all}", file=sys.stderr)

with open(f"{DIR}/delta_raw.json","w") as f:
    json.dump(data, f, indent=1)

# ---------- watermark ----------
try:
    wm = json.load(open(f"{DIR}/fc_atlas_watermark.json"))
except Exception:
    wm = {"repos": {}}
for key in REPOS:
    r = data["repos"][key]
    entry = wm.setdefault("repos", {}).setdefault(key, {})
    entry["repo"] = r["repo"]
    if r.get("latest_main_sha"): entry["latest_main_sha"] = r["latest_main_sha"]
    if r["merged"]: entry["latest_merged_pr"] = max(m["number"] for m in r["merged"])
    allnums = [o["number"] for o in r["open_updated"]]
    if allnums: entry["latest_open_pr"] = max(allnums)
    if r["total_open_prs"] is not None: entry["total_open_prs"] = r["total_open_prs"]
    entry["timestamp"] = NOW
wm["baseline"] = NOW
json.dump(wm, open(f"{DIR}/fc_atlas_watermark.json","w"), indent=2)
print("WATERMARK_UPDATED", file=sys.stderr)
