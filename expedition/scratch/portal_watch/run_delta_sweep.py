#!/usr/bin/env python3
"""LPI-140 live delta sweep: formal-conjectures + atlas-lean."""
import json, subprocess, sys, re
from datetime import datetime, timezone

BASE = "2026-12-20T00:29:49Z"  # last sweep timestamp (delta baseline)
NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"

FC = "google-deepmind/formal-conjectures"
AT = "facebookresearch/atlas-lean"

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}

PILLARS = [
    "bell number", "54767", "touchard", "fuss-catalan", "fuss catalan",
    "supercongruence", "600-cell", "600 cell", "h4", "spherical design",
    "kissing number", "leech", "e8", "lattice", "banaszczyk", "gaussian",
    "schur complement", "effective resistance", "strassen", "matrix multiplication",
    "tensor rank", "kerr", "penrose", "hawking", "krawtchouk", "delsarte",
    "trifference", "cerny", "černý", "fejer", "fejér", "riesz", "farey",
    "stern-brocot", "stern brocot", "dedekind", "continued fraction",
    "ramsey", "hypergraph", "kneser", "transversal",
]

def gh(*args):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        return {"__error__": r.stderr.strip()[:300]}
    try:
        return json.loads(r.stdout)
    except Exception:
        return {"__raw__": r.stdout[:500]}

def slug(msg):
    return (msg or "").split("\n")[0][:120]

def files_of_commit(repo, sha):
    d = gh(f"repos/{repo}/commits/{sha}")
    if "__error__" in d or "files" not in d:
        return []
    return [f["filename"] for f in d["files"]]

def scan_text(text):
    t = (text or "").lower()
    hits = [p for p in PILLARS if p in t]
    nums = {int(n) for n in re.findall(r"#(\d+)", text or "")}
    return hits, nums & TARGETS

report = {"now": NOW, "baseline": BASE, "repos": {}}
alerts = []
top_signals = []

for key, repo, open_per_page in [("fc", FC, 100), ("atlas", AT, 200)]:
    info = {}
    # 1. latest main commit
    main = gh(f"repos/{repo}/commits?per_page=1")
    latest_sha = main[0]["sha"] if isinstance(main, list) and main else None
    # 2. commits since baseline
    commits = gh(f"repos/{repo}/commits?since={BASE}&per_page=40")
    clist = []
    if isinstance(commits, list):
        for c in commits:
            msg = c["commit"]["message"]
            hits, tgt = scan_text(msg + " " + " ".join(f["filename"] for f in c.get("files", [])))
            # fetch files for pillar scanning (batched per commit, but cap)
            fl = files_of_commit(repo, c["sha"])
            hits2, tgt2 = scan_text(msg + " " + " ".join(fl))
            hits = sorted(set(hits) | set(hits2))
            tgt = tgt | tgt2
            clist.append({
                "sha": c["sha"][:10], "date": c["commit"]["author"]["date"],
                "author": c["commit"]["author"]["name"], "msg": slug(msg),
                "files": fl[:8], "pillars": hits, "targets": sorted(tgt),
            })
            if tgt:
                alerts.append(f"[{repo}] COMMIT {c['sha'][:10]} touches target(s) {sorted(tgt)}: {slug(msg)}")
            if hits:
                top_signals.append(f"[{repo}] commit {c['sha'][:10]} ({c['commit']['author']['date']}): {slug(msg)} | pillars: {hits}")
    info["latest_main_sha"] = latest_sha
    info["new_commits"] = clist
    # 3. merged PRs since baseline
    prs = gh(f"search/issues?q=repo:{repo}+is:pr+is:merged+updated:>={BASE}&sort=updated&order=desc&per_page=40")
    merged = []
    items = prs.get("items", []) if isinstance(prs, dict) else []
    for it in items:
        body = (it.get("title","") + " " + (it.get("body") or ""))
        hits, tgt = scan_text(body)
        num = it["number"]
        merged.append({"pr": num, "title": slug(it["title"]), "updated": it["updated_at"],
                       "author": (it.get("user") or {}).get("login"), "pillars": hits})
        if tgt:
            alerts.append(f"[{repo}] MERGED PR #{num} touches target(s) {sorted(tgt)}: {slug(it['title'])}")
        if hits:
            top_signals.append(f"[{repo}] merged PR #{num}: {slug(it['title'])} | pillars: {hits}")
    info["merged_prs"] = merged
    # 4. open PRs
    opacity = gh(f"search/issues?q=repo:{repo}+is:pr+is:open&sort=updated&order=desc&per_page={open_per_page}")
    oitems = opacity.get("items", []) if isinstance(opacity, dict) else []
    total_open = opacity.get("total_count") if isinstance(opacity, dict) else None
    open_new = []
    for it in oitems:
        if it["updated_at"] < BASE and it["created_at"] < BASE:
            continue
        body = (it["title"] + " " + (it.get("body") or ""))
        hits, tgt = scan_text(body)
        num = it["number"]
        open_new.append({"pr": num, "title": slug(it["title"]), "created": it["created_at"],
                         "updated": it["updated_at"], "author": (it.get("user") or {}).get("login"),
                         "pillars": hits, "is_new": it["created_at"] >= BASE})
        if tgt:
            alerts.append(f"[{repo}] OPEN PR #{num} touches target(s) {sorted(tgt)}: {slug(it['title'])}")
        if hits:
            top_signals.append(f"[{repo}] open PR #{num}: {slug(it['title'])} | pillars: {hits}")
    info["open_prs_new_or_updated"] = open_new
    info["total_open_prs"] = total_open
    info["latest_open_pr"] = max([p["pr"] for p in open_new], default=None)
    info["latest_merged_pr"] = max([p["pr"] for p in merged], default=None)
    report["repos"][key] = info

# ---- write watermark ----
wm = {
    "baseline": BASE, "generated": NOW,
    "previous_generated": BASE,
    "repos": {
        "fc": {"repo": FC, "latest_main_sha": report["repos"]["fc"]["latest_main_sha"],
               "latest_merged_pr": report["repos"]["fc"]["latest_merged_pr"] or 10796,
               "latest_open_pr": report["repos"]["fc"]["latest_open_pr"] or 10893,
               "total_open_prs": report["repos"]["fc"]["total_open_prs"], "timestamp": NOW},
        "atlas": {"repo": AT, "latest_main_sha": report["repos"]["atlas"]["latest_main_sha"],
                  "latest_merged_pr": report["repos"]["atlas"]["latest_merged_pr"] or 60627,
                  "latest_open_pr": report["repos"]["atlas"]["latest_open_pr"] or 61203,
                  "total_open_prs": report["repos"]["atlas"]["total_open_prs"], "timestamp": NOW},
    },
}
with open(f"{OUT}/fc_atlas_watermark.json", "w") as f:
    json.dump(wm, f, indent=2)

with open(f"{OUT}/LATEST_DELTA_REPORT.md", "w") as f:
    f.write(f"# LPI-140 Delta Report — {NOW}\n\nBaseline: `{BASE}`\n\n")
    f.write(f"## Collision Alerts ({len(alerts)})\n\n")
    for a in alerts or ["None"]:
        f.write(f"- {a}\n")
    f.write("\n## High-Signal Hits\n\n")
    for s in top_signals[:60] or ["None"]:
        f.write(f"- {s}\n")
    for key in ("fc", "atlas"):
        info = report["repos"][key]
        f.write(f"\n## {info and wm['repos'][key]['repo']} — new commits ({len(info['new_commits'])})\n\n")
        for c in info["new_commits"]:
            f.write(f"- `{c['sha']}` {c['date']} {c['author']}: {c['msg']}"
                    + (f" | targets={c['targets']}" if c["targets"] else "")
                    + (f" | pillars={c['pillars']}" if c["pillars"] else "") + "\n")
        f.write(f"\n### merged PRs ({len(info['merged_prs'])})\n\n")
        for p in info["merged_prs"]:
            f.write(f"- #{p['pr']} {p['updated']} {p['author']}: {p['title']}"
                    + (f" | pillars={p['pillars']}" if p["pillars"] else "") + "\n")
        f.write(f"\n### open PRs new/updated ({len(info['open_prs_new_or_updated'])}), total open={info['total_open_prs']}\n\n")
        for p in info["open_prs_new_or_updated"]:
            f.write(f"- #{p['pr']} {'NEW' if p['is_new'] else 'upd'} {p['updated']} {p['author']}: {p['title']}"
                    + (f" | targets hit!" if False else "")
                    + (f" | pillars={p['pillars']}" if p["pillars"] else "") + "\n")

# ---- summary ----
fc, at = report["repos"]["fc"], report["repos"]["atlas"]
new_open_fc = sum(1 for p in fc["open_prs_new_or_updated"] if p["is_new"])
new_open_at = sum(1 for p in at["open_prs_new_or_updated"] if p["is_new"])
lines = [
    f"# LPI-140 Delta Summary — {NOW}",
    "",
    f"Baseline (last sweep): `{BASE}`",
    "",
    "## Counts",
    f"- formal-conjectures: {len(fc['new_commits'])} new commits, {len(fc['merged_prs'])} merged PRs, {new_open_fc} newly opened PRs (of {len(fc['open_prs_new_or_updated'])} updated), total open = {fc['total_open_prs']} (baseline 1541)",
    f"- atlas-lean: {len(at['new_commits'])} new commits, {len(at['merged_prs'])} merged PRs, {new_open_at} newly opened PRs (of {len(at['open_prs_new_or_updated'])} updated), total open = {at['total_open_prs']} (baseline 24763 / earlier 23447)",
    "",
    f"## Collision Alerts ({len(alerts)})",
    "",
]
lines += [f"- {a}" for a in alerts] or ["- None — no active Erdős target (#151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082) touched."]
lines += ["", "## Top High-Signal Items (pillars)", ""]
lines += [f"- {s}" for s in top_signals[:30]] or ["- None"]
lines += [
    "",
    "## Latest commits (both repos)",
    "",
]
for key in ("fc", "atlas"):
    repo = wm["repos"][key]["repo"]
    lines.append(f"### {repo}")
    for c in report["repos"][key]["new_commits"][:10]:
        lines.append(f"- `{c['sha']}` {c['date']}: {c['msg']}")
    lines.append("")
lines += [
    "## Next-sweep watermark",
    "",
    f"```json\n{json.dumps(wm['repos'], indent=2)}\n```",
]
with open(f"{OUT}/LATEST_DELTA_SUMMARY.md", "w") as f:
    f.write("\n".join(lines) + "\n")

print(json.dumps({
    "now": NOW,
    "alerts": alerts,
    "fc": {"commits": len(fc["new_commits"]), "merged": len(fc["merged_prs"]),
           "open_total": fc["total_open_prs"], "new_open": new_open_fc,
           "latest_sha": fc["latest_main_sha"]},
    "atlas": {"commits": len(at["new_commits"]), "merged": len(at["merged_prs"]),
              "open_total": at["total_open_prs"], "new_open": new_open_at,
              "latest_sha": at["latest_main_sha"]},
    "top_signals_count": len(top_signals),
}, indent=2))
