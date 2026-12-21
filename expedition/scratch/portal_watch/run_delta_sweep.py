#!/usr/bin/env python3
"""LPI-140 delta sweep: formal-conjectures + atlas-lean."""
import json, subprocess, sys, datetime, re, os

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = os.path.join(BASE, "fc_atlas_watermark.json")

def gh(*args):
    p = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} failed: {p.stderr[:500]}")
    return json.loads(p.stdout)

def gh_pages(endpoint, per=100, max_pages=4, **params):
    out = []
    for page in range(1, max_pages + 1):
        q = [f"{endpoint}?per_page={per}&page={page}"]
        for k, v in params.items():
            q.append(f"{k}={v}")
        batch = gh("&".join(q))
        if not batch:
            break
        out.extend(batch)
        if len(batch) < per:
            break
    return out

with open(WM_PATH) as f:
    wm = json.load(f)
baseline = wm.get("baseline", "2026-12-18T14:00:00Z")
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
KEYWORDS = ["bell","54767","touchard","fuss","catalan","supercongru","600-cell","600 cell","h_4","h4","spherical design","kissing","leech","e8","e_8","lattice","banaszczyk","gaussian","schur","resistance","strassen","tensor rank","kerr","penrose","hawking","krawtchouk","delsarte","trifference"," ern","fejer","riesz","farey","stern","brocot","dedekind","continued fraction","ramsey","hypergraph","kneser","erdos","erdős"]

repos = {
    "fc": "google-deepmind/formal-conjectures",
    "atlas": "facebookresearch/atlas-lean",
}

data = {"repos": {}, "collisions": [], "high_signal": []}

def score(text):
    t = text.lower()
    hits = [k for k in KEYWORDS if k in t]
    return hits

for key, repo in repos.items():
    rd = {}
    # latest main SHA
    repo_info = gh(f"repos/{repo}")
    default_branch = repo_info["default_branch"]
    commits = gh_pages(f"repos/{repo}/commits", per=40, sha=default_branch, since=baseline, max_pages=2)
    rd["default_branch"] = default_branch
    rd["commits"] = [{
        "sha": c["sha"], "author": (c["commit"]["author"] or {}).get("name"),
        "date": c["commit"]["author"]["date"], "message": c["commit"]["message"].split("\n")[0],
        "files": [f["filename"] for f in c.get("files", [])],
    } for c in commits]
    rd["latest_main_sha"] = commits[0]["sha"] if commits else wm["repos"][key]["latest_main_sha"]
    # merged PRs since baseline
    merged = gh_pages(f"repos/{repo}/pulls", per=40, state="closed", sort="updated", direction="desc", max_pages=2)
    merged = [p for p in merged if p.get("merged_at") and p["merged_at"] >= baseline]
    rd["merged_prs"] = [{
        "number": p["number"], "title": p["title"], "author": p["user"]["login"],
        "merged_at": p["merged_at"], "labels": [l["name"] for l in p.get("labels", [])],
    } for p in merged[:40]]
    # open PRs
    open_prs = gh_pages(f"repos/{repo}/pulls", per=100, state="open", sort="updated", direction="desc", max_pages=3 if key=="fc" else 2)
    rd["total_open_prs"] = repo_info["open_issues_count"]  # includes issues; refine below
    # get precise open PR count via search
    try:
        srch = gh(f"search/issues?q=repo:{repo}+type:pr+state:open&per_page=1")
        rd["total_open_prs"] = srch["total_count"]
    except Exception:
        pass
    rd["open_prs"] = [{
        "number": p["number"], "title": p["title"], "author": p["user"]["login"],
        "created_at": p["created_at"], "updated_at": p["updated_at"],
        "labels": [l["name"] for l in p.get("labels", [])],
    } for p in open_prs]
    rd["latest_open_pr"] = max((p["number"] for p in open_prs), default=wm["repos"][key]["latest_open_pr"])
    rd["latest_merged_pr"] = max((p["number"] for p in rd["merged_prs"]), default=wm["repos"][key].get("latest_merged_pr"))
    data["repos"][key] = rd

    # collision + high-signal scan
    for c in rd["commits"]:
        text = c["message"] + " " + " ".join(c["files"])
        m = re.findall(r"#(\d+)", text)
        touched = TARGETS & {int(x) for x in m}
        if touched:
            data["collisions"].append({"repo": repo, "type": "commit", "ref": c["sha"][:8], "targets": sorted(touched), "text": text[:200]})
        hits = score(text)
        if hits:
            data["high_signal"].append({"repo": repo, "type": "commit", "ref": c["sha"][:8], "date": c["date"], "title": c["message"][:150], "keywords": hits})
    for p in rd["merged_prs"] + rd["open_prs"]:
        text = p["title"] + " " + " ".join(p["labels"])
        m = re.findall(r"#(\d+)", text)
        touched = TARGETS & {int(x) for x in m}
        num_in_targets = p["number"] in TARGETS
        if touched or num_in_targets:
            data["collisions"].append({"repo": repo, "type": "pr", "ref": f"#{p['number']}", "targets": sorted(touched | ({p['number']} if num_in_targets else set())), "text": p["title"][:200]})
        hits = score(text)
        if hits:
            data["high_signal"].append({"repo": repo, "type": "merged_pr" if p in rd["merged_prs"] else "open_pr", "ref": f"#{p['number']}", "date": p.get("merged_at") or p.get("updated_at"), "title": p["title"][:150], "keywords": hits})

# new watermark
new_wm = dict(wm)
new_wm["baseline"] = wm["repos"]["fc"]["timestamp"]  # previous sweep time as new baseline anchor
new_wm["previous_generated"] = wm.get("generated")
new_wm["generated"] = now
for key in repos:
    rd = data["repos"][key]
    new_wm["repos"][key] = {
        "repo": repos[key],
        "latest_main_sha": rd["latest_main_sha"],
        "latest_merged_pr": rd["latest_merged_pr"],
        "latest_open_pr": rd["latest_open_pr"],
        "total_open_prs": rd["total_open_prs"],
        "timestamp": now,
    }
with open(WM_PATH, "w") as f:
    json.dump(new_wm, f, indent=2)

with open(os.path.join(BASE, "_delta_raw.json"), "w") as f:
    json.dump(data, f, indent=2)

print(json.dumps({
    "now": now,
    "baseline_used": baseline,
    "fc": {"commits": len(data["repos"]["fc"]["commits"]), "merged": len(data["repos"]["fc"]["merged_prs"]), "open_fetched": len(data["repos"]["fc"]["open_prs"]), "total_open": data["repos"]["fc"]["total_open_prs"]},
    "atlas": {"commits": len(data["repos"]["atlas"]["commits"]), "merged": len(data["repos"]["atlas"]["merged_prs"]), "open_fetched": len(data["repos"]["atlas"]["open_prs"]), "total_open": data["repos"]["atlas"]["total_open_prs"]},
    "collisions": data["collisions"],
    "high_signal_count": len(data["high_signal"]),
}, indent=2))
