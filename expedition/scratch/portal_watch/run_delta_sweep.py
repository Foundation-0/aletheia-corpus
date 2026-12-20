#!/usr/bin/env python3
"""Delta sweep for formal-conjectures + atlas-lean."""
import json, subprocess, sys, re
from datetime import datetime, timezone

WM_PATH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/fc_atlas_watermark.json"
REPORT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_REPORT.md"
SUMMARY = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md"

try:
    wm = json.load(open(WM_PATH))
    baseline = wm.get("generated") or wm.get("baseline")
except FileNotFoundError:
    wm = None
    baseline = "2026-12-18T14:00:00Z"

now = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
print(f"baseline={baseline} now={now}", file=sys.stderr)

ERDOS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = ["bell","54767","touchard","fuss","catalan","supercongru","600-cell","600 cell","h_4","spherical design","kissing","leech","e8","e_8","lattice","banaszczyk","gaussian","schur","resistance","strassen","matrix multiplication","tensor rank","kerr","penrose","hawking","krawtchouk","delsarte","trifference","cerny","černý","fejér","fejer","riesz","farey","stern","brocot","dedekind","continued fraction","ramsey","hypergraph","kneser","transversal"]

def gh(endpoint, **params):
    url = f"https://api.github.com{endpoint}"
    if params:
        from urllib.parse import urlencode
        url += "?" + urlencode(params)
    r = subprocess.run(["gh","api",url], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {url} failed: {r.stderr[:300]}")
    return json.loads(r.stdout)

def scan(text, prnum=None):
    t = (text or "").lower()
    hits = []
    if prnum in ERDOS:
        hits.append(f"ERDŐS TARGET #{prnum}")
    for m in re.finditer(r"#(\d+)", text or ""):
        if int(m.group(1)) in ERDOS:
            hits.append(f"references Erdős #{m.group(1)}")
    for p in PILLARS:
        if p in t:
            hits.append(f"pillar:{p}")
    return sorted(set(hits))

repos = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}
data = {}
for key, repo in repos.items():
    print(f"--- {repo}", file=sys.stderr)
    d = {}
    commits = gh(f"/repos/{repo}/commits", per_page=40)
    d["commits"] = [{"sha": c["sha"], "date": c["commit"]["author"]["date"],
                     "author": c["commit"]["author"]["name"],
                     "message": c["commit"]["message"].split("\n")[0]} for c in commits]
    d["latest_main_sha"] = commits[0]["sha"]
    q = f"repo:{repo} is:pr is:merged updated:>={baseline}"
    r = gh("/search/issues", q=q, sort="updated", order="desc", per_page=40)
    d["merged_prs"] = r["items"]
    d["merged_total"] = r["total_count"]
    limit = 100 if key == "fc" else 200
    r = gh("/search/issues", q=f"repo:{repo} is:pr is:open", sort="updated", order="desc", per_page=limit)
    d["open_prs"] = r["items"]
    d["total_open"] = r["total_count"]
    data[key] = d
    print(f"  commits={len(d['commits'])} merged_since_base={d['merged_total']} open_returned={len(d['open_prs'])} total_open={d['total_open']}", file=sys.stderr)

alerts, high_signal = [], []
report = [f"# Delta Report — {now}", "", f"Baseline: `{baseline}`", ""]
summary_counts = {}

for key, repo in repos.items():
    d = data[key]
    report.append(f"## {repo}\n")
    report.append(f"Latest main SHA: `{d['latest_main_sha']}`; total open PRs: {d['total_open']}\n")
    new_commits = [c for c in d["commits"] if c["date"] >= baseline]
    new_merged = [p for p in d["merged_prs"] if (p.get("closed_at") or p.get("updated_at")) >= baseline]
    new_open = [p for p in d["open_prs"] if p.get("created_at", "") >= baseline]
    updated_open = [p for p in d["open_prs"] if p.get("updated_at", "") >= baseline]
    summary_counts[key] = {"new_commits": len(new_commits), "new_merged": len(new_merged),
                           "newly_opened": len(new_open), "open_updated": len(updated_open),
                           "total_open": d["total_open"]}
    report.append(f"New commits since baseline: {len(new_commits)}")
    report.append(f"Merged PRs since baseline: {len(new_merged)} (search total: {d['merged_total']})")
    report.append(f"Newly opened PRs: {len(new_open)}; open PRs updated since baseline: {len(updated_open)}\n")
    report.append("### New commits\n")
    for c in new_commits:
        hits = scan(c["message"])
        line = f"- `{c['sha'][:10]}` {c['date']} {c['author']}: {c['message']}"
        if hits:
            line += f"  **HITS: {', '.join(hits)}**"
            high_signal.append((key, "commit", c["sha"][:10], c["message"], hits))
            if any("ERD" in h for h in hits): alerts.append(f"{repo} commit {c['sha'][:10]}: {hits}")
        report.append(line)
    report.append("\n### Newly merged PRs\n")
    for p in new_merged:
        num = p["number"]; hits = scan(p["title"], num)
        line = f"- PR #{num} {p.get('closed_at') or p.get('updated_at')}: {p['title']}"
        if hits:
            line += f"  **HITS: {', '.join(hits)}**"
            high_signal.append((key, "merged", num, p["title"], hits))
            if any("ERD" in h for h in hits): alerts.append(f"{repo} PR #{num}: {hits}")
        report.append(line)
    report.append("\n### Newly opened PRs\n")
    for p in new_open:
        num = p["number"]; hits = scan(p["title"], num)
        line = f"- PR #{num} {p.get('created_at')}: {p['title']}"
        if hits:
            line += f"  **HITS: {', '.join(hits)}**"
            high_signal.append((key, "open", num, p["title"], hits))
            if any("ERD" in h for h in hits): alerts.append(f"{repo} PR #{num}: {hits}")
        report.append(line)
    report.append("")

wm = wm or {}
wm["baseline"] = wm.get("baseline", baseline)
wm["previous_generated"] = wm.get("generated")
wm["generated"] = now
wm["repos"] = {}
for key, repo in repos.items():
    d = data[key]
    wm["repos"][key] = {"repo": repo, "latest_main_sha": d["latest_main_sha"],
        "latest_merged_pr": max([p["number"] for p in d["merged_prs"]] or [0]),
        "latest_open_pr": max([p["number"] for p in d["open_prs"]] or [0]),
        "total_open_prs": d["total_open"], "timestamp": now}
json.dump(wm, open(WM_PATH, "w"), indent=2)
open(REPORT, "w").write("\n".join(report))

lines = [f"# Delta Summary — {now}", "", f"Baseline: `{baseline}` | Next-sweep watermark: `{now}`", ""]
for key in repos:
    c = summary_counts[key]
    lines.append(f"**{repos[key]}**: {c['new_commits']} new commits, {c['new_merged']} newly merged PRs, "
                 f"{c['newly_opened']} newly opened PRs, {c['open_updated']} open PRs updated; total open = {c['total_open']}")
lines += ["", f"## Collision Alerts: {len(alerts)}", ""]
lines += alerts or ["- none"]
lines += ["", "## Top High-Signal Items", ""]
for key, kind, ref, title, hits in high_signal[:40]:
    lines.append(f"- [{key}/{kind}] {ref}: {title} — {', '.join(hits)}")
lines += ["", f"Total high-signal items: {len(high_signal)}", ""]
open(SUMMARY, "w").write("\n".join(lines))
print(json.dumps({"counts": summary_counts, "alerts": alerts, "high_signal_count": len(high_signal)}, indent=2))
