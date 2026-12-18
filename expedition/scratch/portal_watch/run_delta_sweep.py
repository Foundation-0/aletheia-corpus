#!/usr/bin/env python3
"""LPI-140 delta sweep: formal-conjectures + atlas-lean. Batches all gh api calls."""
import json, subprocess, sys, re
from datetime import datetime, timezone

BASE = "2026-12-18T14:00:00Z"
NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
REPOS = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}
OPEN_LIMIT = {"fc": 100, "atlas": 200}
ERDOS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = ["bell","54767","touchard","fuss","catalan","supercongru","600-cell","h4","spherical design",
 "kissing","leech","e8","lattice","banaszczyk","gaussian","schur","resistance","strassen","tensor rank",
 "matrix multiplication","kerr","penrose","hawking","krawtchouk","delsarte","trifference","cerny",
 "harmonic","isp","fejer","riesz","farey","stern","brocot","dedekind","continued fraction","ramsey",
 "hypergraph","kneser","transversal"]

def gh(*args):
    r = subprocess.run(["gh","api",*args], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        return {"__error__": r.stderr.strip()[:300]}
    return json.loads(r.stdout or "null")

def default_branch(repo):
    d = gh("repos/%s" % repo)
    return d.get("default_branch","main") if isinstance(d,dict) else "main"

def commits_since(repo, branch, since, per_page=40):
    out = gh("repos/%s/commits?sha=%s&since=%s&per_page=%d" % (repo,branch,since,per_page))
    if not isinstance(out,list): return out
    res=[]
    for c in out:
        msg = c["commit"]["message"].split("\n")[0]
        files = [f["filename"] for f in c.get("files",[])] if "files" in c else []
        res.append({"sha":c["sha"][:12],"author":c["commit"]["author"]["name"],
            "date":c["commit"]["author"]["date"],"msg":msg,"files":files})
    # fetch file lists for top commits (files not in list endpoint)
    for c in res[:15]:
        det = gh("repos/%s/commits/%s" % (repo,c["sha"]))
        if isinstance(det,dict) and "files" in det:
            c["files"]=[f["filename"] for f in det["files"]]
            c["msg_full"]=det["commit"]["message"][:600]
    return res

def merged_prs(repo, since, per_page=40):
    out = gh("repos/%s/pulls?state=closed&sort=updated&direction=desc&per_page=%d" % (repo,per_page))
    if not isinstance(out,list): return out
    res=[]
    for p in out:
        ma = p.get("merged_at")
        if not ma: continue
        if ma < since: continue
        res.append({"pr":p["number"],"title":p["title"],"author":p["user"]["login"],
            "merged_at":ma,"labels":[l["name"] for l in p.get("labels",[])]})
    return res[:40]

def open_prs(repo, since, per_page):
    out = gh("repos/%s/pulls?state=open&sort=updated&direction=desc&per_page=%d" % (repo,per_page))
    if not isinstance(out,list): return out, 0
    total = gh("repos/%s/pulls?state=open&per_page=1" % repo)
    # total open count via search
    s = gh("search/issues?q=repo:%s+type:pr+state:open" % repo)
    total_n = s.get("total_count",0) if isinstance(s,dict) else 0
    res=[]
    for p in out:
        res.append({"pr":p["number"],"title":p["title"],"author":p["user"]["login"],
            "created_at":p["created_at"],"updated_at":p["updated_at"],
            "new": p["created_at"]>=since, "labels":[l["name"] for l in p.get("labels",[])]})
    return res, total_n

def scan(text):
    hits=[]
    t=text.lower()
    for e in ERDOS:
        if re.search(r'[# ]%d\b' % e, text) or re.search(r'\bconjecture %d\b' % e, t):
            hits.append("ERDOS#%d"%e)
    for p in PILLARS:
        if p in t: hits.append(p)
    return sorted(set(hits))

data={"baseline":BASE,"generated":NOW,"repos":{}}
for key,repo in REPOS.items():
    br = default_branch(repo)
    print("Fetching %s (branch %s)..." % (repo,br), file=sys.stderr)
    commits = commits_since(repo,br,BASE)
    merged = merged_prs(repo,BASE)
    opens, total_open = open_prs(repo,BASE,OPEN_LIMIT[key])
    data["repos"][key]={"repo":repo,"branch":br,"commits":commits,"merged":merged,
        "open_prs":opens,"total_open":total_open}
    print("  commits=%s merged=%s open=%s total_open=%s" % (
        len(commits) if isinstance(commits,list) else commits,
        len(merged) if isinstance(merged,list) else merged,
        len(opens), total_open), file=sys.stderr)

# watermark
wm={"baseline":BASE,"generated":NOW,"repos":{}}
for key,d in data["repos"].items():
    wm["repos"][key]={
      "repo":d["repo"],
      "latest_main_sha": d["commits"][0]["sha"] if isinstance(d["commits"],list) and d["commits"] else None,
      "latest_merged_pr": max([m["pr"] for m in d["merged"]], default=None),
      "latest_open_pr": max([p["pr"] for p in d["open_prs"]], default=None),
      "total_open_prs": d["total_open"],
      "timestamp": NOW}
with open(OUT+"/fc_atlas_watermark.json","w") as f: json.dump(wm,f,indent=2)
with open(OUT+"/delta_raw.json","w") as f: json.dump(data,f,indent=2)
print("DONE", file=sys.stderr)
