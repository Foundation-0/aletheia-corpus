#!/usr/bin/env python3
"""LPI-140 delta sweep v3: REST pulls/commits endpoints only (search API blocked)."""
import json, subprocess, sys, re
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

WATERMARK = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/fc_atlas_watermark.json"
OUT_RAW = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/delta_raw.json"
wm = json.load(open(WATERMARK))
BASELINE = wm.get("generated") or "2026-12-18T14:00:00Z"
REPOS = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}
NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def run(args):
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError((r.stderr or r.stdout)[:300])
    return r.stdout

def gh_json(path):
    return json.loads(run(["gh", "api", path]))

def slim_pr(p):
    return {"number": p["number"], "title": p["title"], "author": (p.get("user") or {}).get("login"),
            "state": p["state"], "created_at": p["created_at"], "updated_at": p["updated_at"],
            "closed_at": p.get("closed_at"), "merged_at": p.get("merged_at"),
            "labels": [l["name"] for l in p.get("labels", [])],
            "body": (p.get("body") or "")[:1500], "url": p["html_url"]}

def list_prs(repo, state, sort, direction, max_items, since_field, baseline):
    """Page through pulls sorted desc; stop when items older than baseline or max reached."""
    out, page = [], 1
    while len(out) < max_items:
        batch = gh_json(f"repos/{repo}/pulls?state={state}&sort={sort}&direction={direction}&per_page=100&page={page}")
        if not batch: break
        for p in batch:
            if p[since_field] and p[since_field] < baseline:
                return out  # sorted desc: everything after is older
            out.append(slim_pr(p))
            if len(out) >= max_items: return out
        if len(batch) < 100: break
        page += 1
    return out

def total_open(repo):
    out = run(["gh", "api", "-i", f"repos/{repo}/pulls?state=open&per_page=1"])
    m = re.search(r'page=(\d+)>; rel="last"', out)
    return int(m.group(1)) if m else None

def commit_files(repo, sha):
    try:
        d = gh_json(f"repos/{repo}/commits/{sha}")
        return sha[:12], [f["filename"] for f in d.get("files", [])]
    except Exception as e:
        return sha[:12], [f"ERR:{str(e)[:80]}"]

result = {"baseline": BASELINE, "now": NOW, "repos": {}}
for key, repo in REPOS.items():
    print(f"=== {repo} (baseline {BASELINE}) ===", file=sys.stderr)
    R = {}
    # commits: latest 40, filter client-side by committer date
    try:
        cs = gh_json(f"repos/{repo}/commits?per_page=40")
        commits = []
        for c in cs:
            cdate = c["commit"].get("committer", {}).get("date") or c["commit"]["author"]["date"]
            if cdate < BASELINE: continue
            commits.append({"sha": c["sha"][:12],
                            "author": (c.get("author") or {}).get("login") or c["commit"]["author"]["name"],
                            "date": cdate, "message": c["commit"]["message"][:300]})
        with ThreadPoolExecutor(max_workers=10) as ex:
            files = dict(ex.map(lambda c: commit_files(repo, c["sha"]), commits))
        for c in commits: c["files"] = files.get(c["sha"], [])
        R["commits"] = commits
        R["latest_main_sha"] = cs[0]["sha"][:12] if cs else None
    except Exception as e:
        R["commits"] = []; R["latest_main_sha"] = None; print(f"commits error: {e}", file=sys.stderr)
    # merged PRs since baseline (closed sorted by updated desc)
    try:
        closed = list_prs(repo, "closed", "updated", "desc", 100, "updated_at", BASELINE)
        R["merged"] = [p for p in closed if p["merged_at"] and p["merged_at"] >= BASELINE][:40]
    except Exception as e:
        R["merged"] = []; print(f"merged error: {e}", file=sys.stderr)
    # open PRs updated since baseline
    per = 100 if key == "fc" else 200
    try:
        R["open_updated"] = list_prs(repo, "open", "updated", "desc", per, "updated_at", BASELINE)
    except Exception as e:
        R["open_updated"] = []; print(f"open error: {e}", file=sys.stderr)
    # newly created open PRs since baseline
    try:
        R["open_created"] = list_prs(repo, "open", "created", "desc", 100, "created_at", BASELINE)
    except Exception as e:
        R["open_created"] = []; print(f"created error: {e}", file=sys.stderr)
    # totals + watermarks
    try: R["total_open"] = total_open(repo)
    except Exception as e: R["total_open"] = None; print(f"total_open error: {e}", file=sys.stderr)
    try:
        newest = gh_json(f"repos/{repo}/pulls?state=open&per_page=1&sort=created&direction=desc")
        R["newest_open_pr"] = newest[0]["number"] if newest else None
    except Exception: R["newest_open_pr"] = None
    R["latest_merged_pr"] = max((p["number"] for p in R["merged"]), default=None)
    result["repos"][key] = R
    print(f"  commits={len(R['commits'])} merged={len(R['merged'])} open_upd={len(R['open_updated'])} open_new={len(R['open_created'])} total_open={R['total_open']} newest_open={R['newest_open_pr']} sha={R['latest_main_sha']}", file=sys.stderr)

json.dump(result, open(OUT_RAW, "w"), indent=1)
print(f"RAW -> {OUT_RAW}", file=sys.stderr)
