#!/usr/bin/env python3
"""Delta sweep for formal-conjectures & atlas-lean since watermark baseline."""
import json, subprocess, sys, re
from datetime import datetime, timezone

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
with open(f"{BASE}/fc_atlas_watermark.json") as f:
    WM = json.load(f)
BASELINE = WM["baseline"]

REPOS = {
    "fc": {"repo": "google-deepmind/formal-conjectures", "open_limit": 100},
    "atlas": {"repo": "facebookresearch/atlas-lean", "open_limit": 200},
}

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = ["bell","54767","touchard","fuss","catalan","supercongruence","600-cell","h_4","h4",
    "spherical design","kissing","leech","e8","e_8","lattice","banaszczyk","gaussian",
    "schur","resistance","strassen","tensor rank","kerr","penrose","hawking","krawtchouk",
    "delsarte","trifference","cerny","černý","fejer","riesz","farey","stern","brocot",
    "dedekind","continued fraction","ramsey","hypergraph","kneser","transversal"]

def gh(*args):
    r = subprocess.run(["gh","api",*args], capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} failed: {r.stderr[:500]}")
    return json.loads(r.stdout)

def since_ts(s):
    return datetime.fromisoformat(s.replace("Z","+00:00"))

def scan(text, prnum=None):
    t = text.lower()
    hits = []
    if prnum in TARGETS:
        hits.append(f"TARGET-ISSUE-#{prnum}")
    for m in re.finditer(r"#(\d+)", text):
        if int(m.group(1)) in TARGETS:
            hits.append(f"TARGET-#{m.group(1)}")
    for p in PILLARS:
        if p in t:
            hits.append(f"pillar:{p}")
    return sorted(set(hits))

report = {"baseline": BASELINE, "generated": datetime.now(timezone.utc).isoformat().replace("+00:00","Z"), "repos": {}}
alerts = []
top = []

for key, cfg in REPOS.items():
    repo = cfg["repo"]
    old = WM["repos"][key]
    R = {"repo": repo}

    # 1. Commits on main since baseline
    commits = gh(f"repos/{repo}/commits?sha=main&per_page=40")
    new_commits = [c for c in commits if since_ts(c["commit"]["author"]["date"]) > since_ts(BASELINE)]
    R["latest_main_sha"] = commits[0]["sha"] if commits else old["latest_main_sha"]
    R["new_commits"] = []
    for c in new_commits:
        msg = c["commit"]["message"]
        files = [f["filename"] for f in (c.get("files") or [])]
        # fetch file list if not embedded
        if not files:
            try:
                full = gh(f"repos/{repo}/commits/{c['sha']}")
                files = [f["filename"] for f in full.get("files",[])]
            except Exception:
                files = []
        blob = msg + " " + " ".join(files)
        prnums = [int(m.group(1)) for m in re.finditer(r"#(\d+)", msg)]
        hits = scan(blob, prnums[0] if prnums else None)
        entry = {"sha": c["sha"][:12], "date": c["commit"]["author"]["date"],
                 "author": c["commit"]["author"]["name"], "msg": msg.split("\n")[0][:150],
                 "files": files[:8], "hits": hits}
        R["new_commits"].append(entry)
        if hits:
            alerts.append({"repo": repo, "type": "commit", "ref": c["sha"][:12], "hits": hits, "msg": entry["msg"]})
        top.append({"repo": repo, "type": "commit", "ref": c["sha"][:12], "date": entry["date"], "title": entry["msg"], "hits": hits})

    # 2. Recently merged PRs (closed, merged, updated since baseline)
    merged = gh(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=40")
    new_merged = [p for p in merged if p.get("merged_at") and since_ts(p["updated_at"]) > since_ts(BASELINE)]
    R["new_merged_prs"] = []
    for p in new_merged:
        hits = scan(p["title"] + " " + (p.get("body") or "")[:2000], p["number"])
        entry = {"pr": p["number"], "title": p["title"][:150], "author": p["user"]["login"],
                 "merged_at": p["merged_at"], "hits": hits}
        R["new_merged_prs"].append(entry)
        if hits:
            alerts.append({"repo": repo, "type": "merged_pr", "ref": f"#{p['number']}", "hits": hits, "msg": entry["title"]})
        top.append({"repo": repo, "type": "merged_pr", "ref": f"#{p['number']}", "date": p["merged_at"], "title": entry["title"], "hits": hits})
    R["latest_merged_pr"] = max([p["number"] for p in new_merged] + [old["latest_merged_pr"]])

    # 3. Open PRs updated since baseline
    open_prs = gh(f"repos/{repo}/pulls?state=open&sort=updated&direction=desc&per_page={cfg['open_limit']}")
    new_open = [p for p in open_prs if since_ts(p["updated_at"]) > since_ts(BASELINE)]
    newly_created = [p for p in new_open if since_ts(p["created_at"]) > since_ts(BASELINE)]
    R["open_prs_updated_since_baseline"] = len(new_open)
    R["open_prs_newly_created"] = len(newly_created)
    R["total_open_prs"] = len(open_prs) if len(open_prs) < cfg["open_limit"] else old["total_open_prs"]
    # get exact open count via search
    try:
        srch = gh(f"search/issues?q=repo:{repo}+is:pr+is:open&per_page=1")
        R["total_open_prs"] = srch["total_count"]
    except Exception:
        pass
    R["latest_open_pr"] = max([p["number"] for p in open_prs] + [old["latest_open_pr"]])
    R["new_open_sample"] = []
    for p in new_open[:40]:
        hits = scan(p["title"] + " " + (p.get("body") or "")[:1500], p["number"])
        entry = {"pr": p["number"], "title": p["title"][:150], "author": p["user"]["login"],
                 "created_at": p["created_at"], "updated_at": p["updated_at"], "hits": hits,
                 "new": p in newly_created}
        R["new_open_sample"].append(entry)
        if hits:
            alerts.append({"repo": repo, "type": "open_pr", "ref": f"#{p['number']}", "hits": hits, "msg": entry["title"]})
        if hits or p in newly_created:
            top.append({"repo": repo, "type": "open_pr", "ref": f"#{p['number']}", "date": p["updated_at"], "title": entry["title"], "hits": hits})
    R["open_velocity_delta"] = R["total_open_prs"] - old["total_open_prs"]
    R["timestamp"] = report["generated"]
    report["repos"][key] = R

# sort top by date desc, dedupe, take 10
top.sort(key=lambda x: x["date"], reverse=True)
seen = set(); top10 = []
for t in top:
    k = (t["repo"], t["ref"])
    if k not in seen:
        seen.add(k); top10.append(t)
    if len(top10) >= 10: break

report["collision_alerts"] = alerts
report["top10"] = top10

# Save updated watermark
wm = {"baseline": BASELINE, "generated": report["generated"], "repos": {}}
for key, cfg in REPOS.items():
    R = report["repos"][key]
    wm["repos"][key] = {"repo": cfg["repo"], "latest_main_sha": R["latest_main_sha"],
        "latest_merged_pr": R["latest_merged_pr"], "latest_open_pr": R["latest_open_pr"],
        "total_open_prs": R["total_open_prs"], "timestamp": R["timestamp"]}
with open(f"{BASE}/fc_atlas_watermark.json","w") as f:
    json.dump(wm, f, indent=2)
with open(f"{BASE}/delta_raw.json","w") as f:
    json.dump(report, f, indent=2)

# Detailed report
lines = [f"# Delta Report — {report['generated']}", "", f"Baseline: `{BASELINE}`", ""]
for key, cfg in REPOS.items():
    R = report["repos"][key]
    lines += [f"## {cfg['repo']}", "",
        f"- New commits on main since baseline: **{len(R['new_commits'])}** (latest SHA `{R['latest_main_sha'][:12]}`)",
        f"- Newly merged PRs: **{len(R['new_merged_prs'])}** (latest #{R['latest_merged_pr']})",
        f"- Open PRs updated since baseline: **{R['open_prs_updated_since_baseline']}** (newly created: {R['open_prs_newly_created']})",
        f"- Total open PRs: **{R['total_open_prs']}** (velocity delta vs earlier baseline: {R['open_velocity_delta']:+d})",
        ""]
    if R["new_commits"]:
        lines += ["### New commits", ""]
        for c in R["new_commits"]:
            lines.append(f"- `{c['sha']}` {c['date']} {c['author']}: {c['msg']}" + (f" — ALERT {c['hits']}" if c["hits"] else ""))
        lines.append("")
    if R["new_merged_prs"]:
        lines += ["### Newly merged PRs", ""]
        for p in R["new_merged_prs"]:
            lines.append(f"- #{p['pr']} {p['merged_at']} {p['author']}: {p['title']}" + (f" — ALERT {p['hits']}" if p["hits"] else ""))
        lines.append("")
    if R["new_open_sample"]:
        lines += ["### Open PRs updated/created (sample)", ""]
        for p in R["new_open_sample"]:
            lines.append(f"- #{p['pr']} {'NEW' if p['new'] else 'upd'} {p['updated_at']} {p['author']}: {p['title']}" + (f" — ALERT {p['hits']}" if p["hits"] else ""))
        lines.append("")
lines += ["## Collision / Cross-Pollination Alerts", ""]
if alerts:
    for a in alerts:
        lines.append(f"- **{a['repo']}** {a['type']} {a['ref']}: {a['hits']} — {a['msg']}")
else:
    lines.append("- None.")
with open(f"{BASE}/LATEST_DELTA_REPORT.md","w") as f:
    f.write("\n".join(lines))

# Executive summary
s = [f"# Delta Summary — {report['generated']}", "", f"Baseline: `{BASELINE}`", ""]
tot_c = sum(len(report["repos"][k]["new_commits"]) for k in REPOS)
tot_m = sum(len(report["repos"][k]["new_merged_prs"]) for k in REPOS)
tot_o = sum(report["repos"][k]["open_prs_newly_created"] for k in REPOS)
s += [f"- New commits on main: **{tot_c}**", f"- Newly merged PRs: **{tot_m}**",
      f"- Newly opened PRs: **{tot_o}**",
      f"- Open PR velocity: fc {report['repos']['fc']['open_velocity_delta']:+d}, atlas {report['repos']['atlas']['open_velocity_delta']:+d} (total open now fc={report['repos']['fc']['total_open_prs']}, atlas={report['repos']['atlas']['total_open_prs']})",
      "", f"## Collision Alerts: **{len(alerts)}**", ""]
for a in alerts:
    s.append(f"- {a['repo']} {a['type']} {a['ref']}: {', '.join(a['hits'])} — {a['msg']}")
if not alerts: s.append("- None.")
s += ["", "## Top 10 High-Signal Items", ""]
for t in top10:
    s.append(f"- [{t['repo']}] {t['type']} {t['ref']} ({t['date']}) {t['title']}" + (f" — {t['hits']}" if t["hits"] else ""))
s += ["", "## Next-sweep watermark", "", "```json", json.dumps(wm, indent=2), "```"]
with open(f"{BASE}/LATEST_DELTA_SUMMARY.md","w") as f:
    f.write("\n".join(s))

print(json.dumps({"commits": tot_c, "merged": tot_m, "new_open": tot_o, "alerts": len(alerts)}))
