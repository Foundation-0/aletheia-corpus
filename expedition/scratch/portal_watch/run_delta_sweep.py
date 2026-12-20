import json, subprocess, re, sys, os
from urllib.parse import quote
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

WATERMARK = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/fc_atlas_watermark.json"
REPORT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_REPORT.md"
SUMMARY = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md"

wm = {}
if os.path.exists(WATERMARK):
    wm = json.load(open(WATERMARK))
since = wm.get("generated") or "2026-12-18T14:00:00Z"
since = re.sub(r"\.\d+Z$", "Z", since)  # normalize to whole seconds
def pt(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00")) if s else None
SINCE_DT = pt(since)
now = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")

REPOS = {
    "fc": {"repo": "google-deepmind/formal-conjectures", "open_limit": 100},
    "atlas": {"repo": "facebookresearch/atlas-lean", "open_limit": 200},
}

TARGETS = [151,195,243,273,311,361,600,616,628,642,644,686,1056,1082]
PILLARS = ["bell","54767","touchard","fuss-catalan","fuss catalan","supercongruence",
    "600-cell","600 cell","spherical design","kissing","leech","e8","lattice","banaszczyk",
    "gaussian","schur complement","effective resistance","strassen","matrix multiplication",
    "tensor rank","kerr","penrose","hawking","krawtchouk","delsarte","trifference","cerny",
    "černý","fejer","fejér","farey","stern-brocot","stern brocot","dedekind","continued fraction",
    "ramsey","hypergraph","transversal","kneser","erdős","erdos","h_4","h4"]

def gh(path, paginate=False):
    cmd = ["gh", "api"] + (["--paginate", "--slurp"] if paginate else []) + [path]
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {path}: {r.stderr.strip()[:300]}")
    data = json.loads(r.stdout)
    if paginate and isinstance(data, list):
        flat = []
        for page in data:
            if isinstance(page, list):
                flat.extend(page)
            elif isinstance(page, dict) and "items" in page:
                flat.extend(page["items"])
            else:
                flat.append(page)
        return flat
    return data

def gh_items(path):
    d = gh(path)
    if isinstance(d, dict) and "items" in d:
        return d["items"]
    return d if isinstance(d, list) else [d]

def scan_text(text):
    t = (text or "").lower()
    hits = []
    for n in TARGETS:
        if re.search(rf"#{n}\b", text or ""):
            hits.append(f"TARGET#{n}")
    for p in PILLARS:
        if p in t:
            hits.append(f"pillar:{p}")
    return sorted(set(hits))

results = {}
for key, cfg in REPOS.items():
    repo = cfg["repo"]
    R = {}
    # latest main sha
    c = gh(f"repos/{repo}/commits?sha=main&per_page=1")
    R["latest_main_sha"] = c[0]["sha"]
    # commits since baseline
    commits = gh(f"repos/{repo}/commits?sha=main&since={since}&per_page=40")
    def detail(sh):
        try:
            d = gh(f"repos/{repo}/commits/{sh}")
            return sh, [f["filename"] for f in d.get("files", [])]
        except Exception:
            return sh, []
    with ThreadPoolExecutor(max_workers=10) as ex:
        files_map = dict(ex.map(detail, [c["sha"] for c in commits]))
    R["commits"] = [{
        "sha": c["sha"][:12], "author": c["commit"]["author"]["name"],
        "date": c["commit"]["author"]["date"],
        "message": c["commit"]["message"].split("\n")[0][:160],
        "files": files_map.get(c["sha"], [])[:15],
        "hits": scan_text(c["commit"]["message"] + " " + " ".join(files_map.get(c["sha"], []))),
    } for c in commits]
    # merged PRs since baseline (closed list, first pages sorted by updated desc)
    closed = []
    for page in (1, 2, 3):
        closed.extend(gh(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=100&page={page}"))
    merged = [p for p in closed if p.get("merged_at") and pt(p["merged_at"]) >= SINCE_DT][:40]
    R["merged_prs"] = [{
        "number": p["number"], "title": p["title"][:160], "author": p["user"]["login"],
        "merged_at": p["merged_at"],
        "labels": [l["name"] for l in p.get("labels", [])],
        "hits": scan_text(p["title"]),
    } for p in merged]
    R["latest_merged_pr"] = max([p["number"] for p in merged], default=None)
    # open PRs updated since baseline via search API
    q = f"repo:{repo} is:pr is:open updated:>={since}"
    open_prs = []
    for page in (1, 2):
        open_prs.extend(gh_items(f"search/issues?q={quote(q)}&sort=updated&order=desc&per_page=100&page={page}"))
    open_prs = open_prs[:cfg["open_limit"]]
    newly_opened = [p for p in open_prs if pt(p["created_at"]) >= SINCE_DT]
    R["open_prs"] = [{
        "number": p["number"], "title": p["title"][:160], "author": p["user"]["login"],
        "updated_at": p["updated_at"], "created_at": p["created_at"],
        "labels": [l["name"] for l in p.get("labels", [])],
        "hits": scan_text(p["title"]),
    } for p in open_prs]
    R["newly_opened"] = [p for p in R["open_prs"] if pt(p["created_at"]) >= SINCE_DT]
    newly_opened = R["newly_opened"]
    R["latest_open_pr"] = max([p["number"] for p in open_prs], default=None)
    # total open count
    tot = gh(f"search/issues?q={quote(f'repo:{repo} is:pr is:open')}&per_page=1")
    R["total_open_prs"] = tot["total_count"]
    results[key] = R
    print(f"[{key}] commits={len(R['commits'])} merged={len(R['merged_prs'])} open_updated={len(R['open_prs'])} newly_opened={len(newly_opened)} total_open={R['total_open_prs']}", file=sys.stderr)

# collision scan
collisions = []
for key, R in results.items():
    for coll in ("commits", "merged_prs", "open_prs"):
        for item in R[coll]:
            for h in item["hits"]:
                if h.startswith("TARGET"):
                    collisions.append({"repo": key, "type": coll, "ref": item.get("sha") or item.get("number"), "hit": h, "title": item.get("message") or item.get("title")})

# update watermark
new_wm = dict(wm)
new_wm["previous_generated"] = wm.get("generated")
new_wm["generated"] = now
new_wm["baseline"] = wm.get("baseline", since)
new_wm["repos"] = {}
for key, cfg in REPOS.items():
    R = results[key]
    prev = (wm.get("repos") or {}).get(key, {})
    new_wm["repos"][key] = {
        "repo": cfg["repo"],
        "latest_main_sha": R["latest_main_sha"],
        "latest_merged_pr": R["latest_merged_pr"] or prev.get("latest_merged_pr"),
        "latest_open_pr": R["latest_open_pr"] or prev.get("latest_open_pr"),
        "total_open_prs": R["total_open_prs"],
        "timestamp": now,
    }
json.dump(new_wm, open(WATERMARK, "w"), indent=2)

json.dump({"since": since, "now": now, "results": results, "collisions": collisions}, open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/_delta_raw.json", "w"), indent=2)
print(json.dumps({"since": since, "now": now, "collisions": collisions}, indent=2))
