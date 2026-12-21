#!/usr/bin/env python3
"""LPI-140 live delta sweep: formal-conjectures + atlas-lean."""
import json, subprocess, sys, datetime, re, os

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = os.path.join(BASE, "fc_atlas_watermark.json")
REPOS = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}
TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLAR_PATTERNS = [
    ("Bell/Touchard/54767", r"bell number|touchard|54767"),
    ("Fuss-Catalan", r"fuss.?catalan"),
    ("supercongruence", r"supercongruence|super congruence"),
    ("600-cell/H4/designs", r"600.cell|h_4|h4|spherical design|kissing number"),
    ("Leech/E8/lattice", r"leech|e_8|e8|banaszczyk|discrete gaussian|lattice"),
    ("Schur/resistance", r"schur complement|effective resistance"),
    ("Strassen/matmul", r"strassen|matrix multiplication|tensor rank"),
    ("Kerr/relativity", r"kerr|penrose|hawking|relativity"),
    ("Krawtchouk/Delsarte", r"krawtchouk|delsarte|trifference|cerny|černý"),
    ("Fejer-Riesz/ISP", r"fej[eé]r|fejer|riess|riesz|discrete harmonic"),
    ("Farey/Stern-Brocot", r"farey|stern.brocot|dedekind|continued fraction"),
    ("Ramsey/Kneser", r"ramsey|kneser|hypergraph transversal"),
]

def gh(*args):
    p = subprocess.run(["gh", "api", *args], capture_output=True, text=True, timeout=120)
    if p.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} failed: {p.stderr[:500]}")
    return json.loads(p.stdout)

def link_pr_numbers(text):
    return {int(m) for m in re.findall(r"#(\d{1,6})", text or "")}

def scan(text, sha, prnum, kind, repo):
    t = (text or "").lower()
    hits = []
    for name, pat in PILLAR_PATTERNS:
        if re.search(pat, t):
            hits.append(name)
    collisions = sorted(n for n in link_pr_numbers(text) if n in TARGETS)
    return {"kind": kind, "repo": repo, "sha": sha, "pr": prnum,
            "pillars": hits, "target_collisions": collisions}

with open(WM_PATH) as f:
    wm = json.load(f)
baseline = wm.get("baseline", "2026-12-18T14:00:00Z")
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

report = {"baseline": baseline, "generated": now, "repos": {}}
new_watermark = {"baseline": baseline, "generated": now, "previous_generated": wm.get("generated"), "repos": {}}
alerts = []
top_items = []  # (score, repo, kind, label, detail)

for key, repo in REPOS.items():
    prev = wm.get("repos", {}).get(key, {})
    R = {"repo": repo}
    # 1. latest commit on default branch + commits since baseline
    commits = gh(f"repos/{repo}/commits?per_page=40")
    latest_sha = commits[0]["sha"] if commits else None
    since_commits = [c for c in commits if c["commit"]["author"]["date"] > baseline]
    R["latest_main_sha"] = latest_sha
    R["new_commits_since_baseline"] = len(since_commits)
    R["commits"] = []
    for c in since_commits:
        msg = c["commit"]["message"]
        files = [f["filename"] for f in (c.get("files") or [])]
        # fetch file list if not embedded (list endpoint lacks files)
        if not files:
            try:
                detail = gh(f"repos/{repo}/commits/{c['sha']}")
                files = [f["filename"] for f in detail.get("files", [])]
            except Exception:
                files = []
        entry = {"sha": c["sha"][:12], "author": c["commit"]["author"]["name"],
                 "date": c["commit"]["author"]["date"],
                 "message": msg.splitlines()[0][:160], "files": files[:20]}
        R["commits"].append(entry)
        sc = scan(msg + " " + " ".join(files), c["sha"], None, "commit", key)
        if sc["target_collisions"]:
            alerts.append(f"TARGET COLLISION {key} commit {c['sha'][:12]}: PRs {sc['target_collisions']}")
        if sc["pillars"]:
            top_items.append((2, key, "commit", c["sha"][:12], f"{entry['message']} | pillars: {sc['pillars']}"))
    # 2. merged PRs since baseline
    prs = gh(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=40")
    merged = [p for p in prs if p.get("merged_at") and p["merged_at"] > baseline]
    R["new_merged_prs"] = len(merged)
    R["merged_prs"] = []
    for p in merged:
        entry = {"pr": p["number"], "title": p["title"][:160], "author": p["user"]["login"],
                 "merged_at": p["merged_at"], "labels": [l["name"] for l in p.get("labels", [])]}
        R["merged_prs"].append(entry)
        sc = scan(p["title"] + " " + (p.get("body") or "")[:2000], None, p["number"], "merged_pr", key)
        if p["number"] in TARGETS or sc["target_collisions"]:
            alerts.append(f"TARGET COLLISION {key} merged PR #{p['number']}: {p['title'][:100]}")
        if sc["pillars"] or p["number"] in TARGETS:
            top_items.append((3, key, "merged_pr", f"#{p['number']}", f"{p['title'][:120]} | pillars: {sc['pillars']}"))
    # 3. open PRs
    per = 100 if key == "fc" else 200
    open_prs = gh(f"repos/{repo}/pulls?state=open&sort=updated&direction=desc&per_page={per}")
    total_open = gh(f"repos/{repo}").get("open_issues_count")  # includes issues; use search for PR-only
    # PR-only open count via search API
    try:
        s = gh(f"search/issues?q=repo:{repo}+type:pr+state:open&per_page=1")
        total_open_prs = s["total_count"]
    except Exception:
        total_open_prs = None
    newly = [p for p in open_prs if p["created_at"] > baseline]
    updated = [p for p in open_prs if p["updated_at"] > baseline]
    R["total_open_prs"] = total_open_prs
    R["prev_total_open_prs"] = prev.get("total_open_prs")
    R["open_pr_velocity_delta"] = (total_open_prs - prev.get("total_open_prs")) if (total_open_prs is not None and prev.get("total_open_prs")) else None
    R["newly_opened_prs"] = len(newly)
    R["updated_open_prs"] = len(updated)
    R["open_prs_sample"] = [{"pr": p["number"], "title": p["title"][:140], "author": p["user"]["login"],
                             "created_at": p["created_at"], "updated_at": p["updated_at"],
                             "labels": [l["name"] for l in p.get("labels", [])]}
                            for p in open_prs[:60]]
    for p in newly + [p for p in updated if p not in newly]:
        sc = scan(p["title"] + " " + (p.get("body") or "")[:2000], None, p["number"], "open_pr", key)
        if p["number"] in TARGETS or sc["target_collisions"]:
            alerts.append(f"TARGET COLLISION {key} open PR #{p['number']}: {p['title'][:100]}")
        if sc["pillars"] or p["number"] in TARGETS:
            top_items.append((1, key, "open_pr", f"#{p['number']}", f"{p['title'][:120]} | pillars: {sc['pillars']}"))
    # latest open PR number
    R["latest_open_pr"] = max([p["number"] for p in open_prs], default=prev.get("latest_open_pr"))
    R["latest_merged_pr"] = max([p["number"] for p in merged], default=prev.get("latest_merged_pr"))
    R["timestamp"] = now
    report["repos"][key] = R
    new_watermark["repos"][key] = {
        "repo": repo, "latest_main_sha": latest_sha,
        "latest_merged_pr": R["latest_merged_pr"], "latest_open_pr": R["latest_open_pr"],
        "total_open_prs": total_open_prs, "timestamp": now}

report["alerts"] = alerts
report["top_items"] = sorted(top_items, key=lambda x: -x[0])[:40]

with open(WM_PATH, "w") as f:
    json.dump(new_watermark, f, indent=2)
with open(os.path.join(BASE, "delta_raw.json"), "w") as f:
    json.dump(report, f, indent=2)
print(json.dumps({"alerts": alerts, "counts": {k: {kk: vv for kk, vv in v.items() if kk.startswith(("new_", "total_", "open_pr_velocity"))} for k, v in report["repos"].items()}}, indent=2))
