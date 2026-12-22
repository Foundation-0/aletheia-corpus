#!/usr/bin/env python3
"""LPI-140 delta sweep for formal-conjectures & atlas-lean."""
import json, subprocess, sys, re
from datetime import datetime, timezone

WS = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = WS + "/fc_atlas_watermark.json"

with open(WM_PATH) as f:
    wm = json.load(f)
BASELINE = wm.get("baseline", "2026-12-18T14:00:00Z")
# Use last sweep generated time as the delta baseline if newer
LAST_GEN = wm.get("generated")
if LAST_GEN and LAST_GEN > BASELINE:
    BASELINE = LAST_GEN
print(f"# Baseline: {BASELINE}", file=sys.stderr)

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = ["bell","54767","touchard","fuss","catalan","supercongru","600-cell","h4","spherical design",
           "kissing","leech","e8","lattice","banaszczyk","gaussian","schur","resistance","strassen",
           "matrix multiplication","tensor rank","kerr","penrose","hawking","krawtchouk","delsarte",
           "trifference","cerny","černý","fejer","féjer","riesz","farey","stern-brocot","dedekind",
           "continued fraction","ramsey","hypergraph","kneser","transversal"]

def gh(*args):
    r = subprocess.run(["gh","api",*args], capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} failed: {r.stderr[:500]}")
    return json.loads(r.stdout)

def iso(s):
    return datetime.fromisoformat(s.replace("Z","+00:00"))

def scan(text, prnum=None):
    """Return list of collision signals."""
    hits = []
    low = text.lower()
    if prnum in TARGETS:
        hits.append(f"TARGET #{prnum}")
    # target refs like #151 in text
    for m in re.finditer(r'#(\d+)', text):
        if int(m.group(1)) in TARGETS:
            hits.append(f"refs TARGET #{m.group(1)}")
    for p in PILLARS:
        if p in low:
            hits.append(f"pillar:{p}")
    return sorted(set(hits))

repos = {
    "fc": "google-deepmind/formal-conjectures",
    "atlas": "facebookresearch/atlas-lean",
}
open_limits = {"fc": 100, "atlas": 200}
out = {"baseline": BASELINE, "repos": {}}
alerts = []
top_signals = []

for key, repo in repos.items():
    print(f"# --- {repo} ---", file=sys.stderr)
    # 1. commits on main since baseline
    commits = gh(f"repos/{repo}/commits?sha=main&per_page=40")
    new_commits = [c for c in commits if iso(c["commit"]["author"]["date"]) > iso(BASELINE)]
    cinfo = []
    for c in new_commits:
        msg = c["commit"]["message"].split("\n")[0]
        files = [f["filename"] for f in (c.get("files") or [])]
        # files not always present in list endpoint; fetch detail only if signal
        sig = scan(msg + " " + " ".join(files))
        cinfo.append({"sha": c["sha"][:12], "author": c["commit"]["author"]["name"],
                      "date": c["commit"]["author"]["date"], "msg": msg, "signals": sig})
        if sig:
            top_signals.append({"repo": key, "type": "commit", "id": c["sha"][:12], "msg": msg, "signals": sig})
            alerts.append(f"{key} commit {c['sha'][:12]}: {msg} -> {sig}")
    # 2. recently merged PRs (updated desc, merged since baseline)
    prs = gh(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=40")
    merged = []
    for p in prs:
        if p.get("merged_at") and iso(p["merged_at"]) > iso(BASELINE):
            sig = scan(p["title"], p["number"])
            merged.append({"pr": p["number"], "title": p["title"], "author": p["user"]["login"],
                           "merged_at": p["merged_at"], "labels": [l["name"] for l in p.get("labels",[])], "signals": sig})
            if sig:
                top_signals.append({"repo": key, "type": "merged", "id": p["number"], "msg": p["title"], "signals": sig})
                alerts.append(f"{key} merged PR #{p['number']}: {p['title']} -> {sig}")
    # 3. open PRs updated since baseline
    opens = gh(f"repos/{repo}/pulls?state=open&sort=updated&direction=desc&per_page={open_limits[key]}")
    # total open count via search
    total = gh(f"search/issues?q=repo:{repo}+type:pr+state:open&per_page=1").get("total_count")
    new_open, upd_open = [], []
    for p in opens:
        created_new = iso(p["created_at"]) > iso(BASELINE)
        updated = iso(p["updated_at"]) > iso(BASELINE)
        if created_new or updated:
            sig = scan(p["title"], p["number"])
            rec = {"pr": p["number"], "title": p["title"], "author": p["user"]["login"],
                   "created_at": p["created_at"], "updated_at": p["updated_at"],
                   "new": created_new, "labels": [l["name"] for l in p.get("labels",[])], "signals": sig}
            (new_open if created_new else upd_open).append(rec)
            if sig:
                top_signals.append({"repo": key, "type": "open", "id": p["number"], "msg": p["title"], "signals": sig})
                alerts.append(f"{key} open PR #{p['number']}: {p['title']} -> {sig}")
    # latest SHAs / PR numbers for watermark
    latest_main = commits[0]["sha"] if commits else wm["repos"][key]["latest_main_sha"]
    all_prs_nums = [p["number"] for p in prs] + [p["number"] for p in opens]
    out["repos"][key] = {
        "repo": repo,
        "latest_main_sha": latest_main,
        "latest_merged_pr": max([m["pr"] for m in merged], default=wm["repos"][key]["latest_merged_pr"]),
        "latest_open_pr": max([p["number"] for p in opens], default=wm["repos"][key]["latest_open_pr"]),
        "total_open_prs": total,
        "prev_total_open_prs": wm["repos"][key]["total_open_prs"],
        "n_new_commits": len(cinfo),
        "n_merged": len(merged),
        "n_new_open": len(new_open),
        "n_updated_open": len(upd_open),
        "commits": cinfo, "merged": merged, "new_open": new_open, "updated_open": upd_open,
    }

now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
out["generated"] = now
out["alerts"] = alerts
out["top_signals"] = top_signals

with open(WS + "/delta_raw.json", "w") as f:
    json.dump(out, f, indent=1)

# update watermark
wm["baseline"] = now
wm["generated"] = now
for key in repos:
    r = out["repos"][key]
    wm["repos"][key].update({
        "latest_main_sha": r["latest_main_sha"],
        "latest_merged_pr": r["latest_merged_pr"],
        "latest_open_pr": r["latest_open_pr"],
        "total_open_prs": r["total_open_prs"],
        "timestamp": now,
    })
with open(WM_PATH, "w") as f:
    json.dump(wm, f, indent=2)
print(json.dumps({k: {kk: vv for kk, vv in v.items() if kk.startswith(("n_", "total", "prev"))} for k, v in out["repos"].items()}, indent=1))
print(f"ALERTS: {len(alerts)}")
for a in alerts[:50]:
    print("  " + a)
