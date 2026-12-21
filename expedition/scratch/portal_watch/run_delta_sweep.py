#!/usr/bin/env python3
"""LPI-140 delta sweep: formal-conjectures + atlas-lean. Usage: run_delta_sweep.py <since_iso>"""
import json, subprocess, sys, os, re
from datetime import datetime, timezone

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
SINCE = sys.argv[1] if len(sys.argv) > 1 else "2026-12-20T23:59:33Z"
NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

REPOS = {
    "fc": "google-deepmind/formal-conjectures",
    "atlas": "facebookresearch/atlas-lean",
}

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = ["bell","54767","touchard","fuss","catalan","supercongruence","600-cell","h_4","h4",
    "spherical design","kissing","leech","e8","lattice","banaszczyk","gaussian","schur",
    "resistance","strassen","tensor rank","matrix multiplication","kerr","penrose","hawking",
    "krawtchouk","delsarte","trifference","cerny","černý","fejer","riesz","farey","stern-brocot",
    "dedekind","continued fraction","ramsey","hypergraph","kneser","transversal"]

def gh(*args):
    r = subprocess.run(["gh","api",*args], capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} failed: {r.stderr[:500]}")
    return json.loads(r.stdout) if r.stdout.strip() else None

def parse_dt(s):
    return datetime.fromisoformat(s.replace("Z","+00:00")) if s else None

def touched_files(commit):
    try:
        d = gh("repos/{}/commits/{}".format(REPO, commit["sha"]))
        return [f["filename"] for f in d.get("files",[])]
    except Exception:
        return []

def scan(text, files):
    t = (text + " " + " ".join(files)).lower()
    hits = [p for p in PILLARS if p in t]
    nums = set(int(m) for m in re.findall(r"#(\d+)", text))
    for f in files:
        for m in re.findall(r"(\d+)", os.path.basename(f)):
            nums.add(int(m))
    collisions = sorted(n for n in nums if n in TARGETS)
    return hits, collisions

report = {"since": SINCE, "now": NOW, "repos": {}}
alerts = []
top = []

for key, REPO in REPOS.items():
    since_dt = parse_dt(SINCE)
    # 1. commits on main since baseline
    commits = gh(f"repos/{REPO}/commits?sha=main&per_page=40")
    new_commits = [c for c in commits if parse_dt(c["commit"]["author"]["date"]) > since_dt]
    c_entries = []
    for c in new_commits:
        msg = c["commit"]["message"].split("\n")[0]
        files = touched_files(c)
        hits, coll = scan(c["commit"]["message"] + " " + msg, files)
        e = {"sha": c["sha"][:12], "author": c["commit"]["author"]["name"],
             "date": c["commit"]["author"]["date"], "msg": msg, "files": files[:8],
             "pillars": hits, "collisions": coll}
        c_entries.append(e)
        top.append(("commit", key, e))
        if coll: alerts.append((key, "commit", c["sha"][:12], coll, msg))
    # 2. merged PRs updated since baseline
    prs = gh(f"repos/{REPO}/pulls?state=closed&sort=updated&direction=desc&per_page=40")
    merged = [p for p in prs if p.get("merged_at") and parse_dt(p["updated_at"]) > since_dt]
    m_entries = []
    for p in merged:
        body = (p.get("body") or "")[:2000]
        hits, coll = scan(p["title"] + " " + body, [])
        e = {"pr": p["number"], "title": p["title"], "author": p["user"]["login"],
             "merged_at": p["merged_at"], "labels": [l["name"] for l in p.get("labels",[])],
             "pillars": hits, "collisions": coll}
        m_entries.append(e)
        top.append(("merged_pr", key, e))
        if coll: alerts.append((key, "merged_pr", p["number"], coll, p["title"]))
    # 3. open PRs
    per = 100 if key == "fc" else 200
    open_prs = gh(f"repos/{REPO}/pulls?state=open&sort=updated&direction=desc&per_page={per}")
    new_open = [p for p in open_prs if parse_dt(p["updated_at"]) > since_dt]
    newly_created = [p for p in new_open if parse_dt(p["created_at"]) > since_dt]
    o_entries = []
    for p in new_open:
        body = (p.get("body") or "")[:2000]
        hits, coll = scan(p["title"] + " " + body, [])
        e = {"pr": p["number"], "title": p["title"], "author": p["user"]["login"],
             "created_at": p["created_at"], "updated_at": p["updated_at"],
             "new": p in newly_created, "labels": [l["name"] for l in p.get("labels",[])],
             "pillars": hits, "collisions": coll}
        o_entries.append(e)
        if coll: alerts.append((key, "open_pr", p["number"], coll, p["title"]))
    # total open count
    total = gh(f"repos/{REPO}/pulls?state=open&per_page=1")
    # use link header via gh? fallback: search API
    try:
        sr = gh(f"search/issues?q=repo:{REPO}+is:pr+is:open&per_page=1")
        total_open = sr["total_count"]
    except Exception:
        total_open = None
    latest_main_sha = commits[0]["sha"] if commits else None
    latest_merged = max([p["number"] for p in merged], default=None)
    latest_open = max([p["number"] for p in open_prs], default=None)
    report["repos"][key] = {
        "repo": REPO, "new_commits": c_entries, "merged_prs": m_entries,
        "open_prs_updated": o_entries, "newly_created_open": [p["number"] for p in newly_created],
        "total_open_prs": total_open, "latest_main_sha": latest_main_sha,
        "latest_merged_pr": latest_merged, "latest_open_pr": latest_open,
    }

# sort top by date desc
def topdate(e):
    return e.get("date") or e.get("merged_at") or e.get("updated_at") or ""
top.sort(key=lambda x: topdate(x[2]), reverse=True)

watermark = {"baseline": SINCE, "generated": NOW, "previous_generated": SINCE, "repos": {}}
for key in REPOS:
    r = report["repos"][key]
    watermark["repos"][key] = {
        "repo": r["repo"], "latest_main_sha": r["latest_main_sha"],
        "latest_merged_pr": r["latest_merged_pr"], "latest_open_pr": r["latest_open_pr"],
        "total_open_prs": r["total_open_prs"], "timestamp": NOW,
    }
with open(os.path.join(BASE, "fc_atlas_watermark.json"), "w") as f:
    json.dump(watermark, f, indent=2)
with open(os.path.join(BASE, "delta_raw.json"), "w") as f:
    json.dump({"report": report, "alerts": alerts}, f, indent=2, default=str)

print(json.dumps({
    "since": SINCE, "now": NOW,
    "counts": {k: {"new_commits": len(v["new_commits"]), "merged_prs": len(v["merged_prs"]),
                   "open_updated": len(v["open_prs_updated"]), "newly_created": len(v["newly_created_open"]),
                   "total_open": v["total_open_prs"]} for k, v in report["repos"].items()},
    "alerts": alerts,
    "top10": [{"kind": k, "repo": r, **e} for k, r, e in top[:10]],
}, indent=2, default=str))
