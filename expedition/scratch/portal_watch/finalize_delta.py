#!/usr/bin/env python3
import json, os
OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
d = json.load(open(os.path.join(OUT, "delta_raw.json")))
gen = d["generated"]; base = d["baseline"]

# watermark
wm = {"baseline": base, "generated": gen, "previous_generated": base, "repos": {}}
for k, v in d["repos"].items():
    wm["repos"][k] = {"repo": "google-deepmind/formal-conjectures" if k=="fc" else "facebookresearch/atlas-lean",
        "latest_main_sha": v["latest_main_sha"],
        "latest_merged_pr": v["latest_merged_pr"] or (json.load(open(os.path.join(OUT,"fc_atlas_watermark.json")))["repos"][k]["latest_merged_pr"] if k=="fc" else None),
        "latest_open_pr": v["latest_open_pr"], "total_open_prs": v["total_open_prs"], "timestamp": gen}
json.dump(wm, open(os.path.join(OUT,"fc_atlas_watermark.json"),"w"), indent=2)

L = []
L.append(f"# LPI-140 Delta Report — {gen}\n")
L.append(f"Baseline (last sweep): `{base}`\n")
L.append(f"## Collision Alerts ({len(d['alerts'])})\n")
for a in d["alerts"]: L.append(f"- **{a}**")
if not d["alerts"]: L.append("- None\n")
for k, name in [("fc","google-deepmind/formal-conjectures"),("atlas","facebookresearch/atlas-lean")]:
    v = d["repos"][k]
    L.append(f"\n## {name}\n")
    L.append(f"- New commits on main since baseline: **{len(v['commits'])}** (latest SHA: `{v['latest_main_sha']}`)")
    L.append(f"- Newly merged PRs: **{len(v['merged_prs'])}**")
    L.append(f"- Open PRs updated/created since baseline: **{len(v['open_prs'])}**")
    L.append(f"- Total open PRs (open_issues_count): **{v['total_open_prs']}** | latest open PR#: {v['latest_open_pr']}\n")
    L.append("### New commits\n")
    for c in v["commits"]:
        L.append(f"- `{c['sha']}` {c['date']} {c['author']}: {c['msg']}" + (f" | HITS: {c['hits']}" if c["hits"] else ""))
    L.append("\n### Newly merged PRs\n")
    for m in v["merged_prs"]:
        L.append(f"- #{m['pr']} {m['merged_at']} {m['author']}: {m['title']}" + (f" | HITS: {m['hits']}" if m["hits"] else ""))
    L.append("\n### Open PRs updated since baseline\n")
    for o in v["open_prs"]:
        L.append(f"- #{o['pr']} {o['updated_at']} {o['author']}: {o['title']}" + (f" | HITS: {o['hits']}" if o["hits"] else ""))
open(os.path.join(OUT,"LATEST_DELTA_REPORT.md"),"w").write("\n".join(L))

# Summary <=30 lines
fc, at = d["repos"]["fc"], d["repos"]["atlas"]
S = []
S.append(f"# Delta Summary — {gen} (baseline {base})")
S.append("")
S.append(f"**Counts:** fc: {len(fc['commits'])} new commits, {len(fc['merged_prs'])} merged PRs, {len(fc['open_prs'])} open PRs touched | atlas: {len(at['commits'])} commits, {len(at['merged_prs'])} merged, {len(at['open_prs'])} open touched")
S.append(f"**Open PR totals:** fc {fc['total_open_prs']} (was 1646), atlas {at['total_open_prs']} (was 24864 / your 23447 baseline) — both rising")
S.append(f"**Collision Alerts: {len(d['alerts'])}**")
for a in d["alerts"]: S.append(f"- {a}")
S.append("")
S.append("**Top high-signal items:**")
for k in ("fc","atlas"):
    v = d["repos"][k]
    for c in v["commits"]:
        if c["hits"]: S.append(f"- [{k} commit {c['sha']}] {c['msg']} (hits: {', '.join(c['hits'])})")
    for m in v["merged_prs"]:
        S.append(f"- [{k} merged #{m['pr']}] {m['title']}" + (f" (hits: {', '.join(m['hits'])})" if m["hits"] else ""))
    n=0
    for o in v["open_prs"]:
        if o["hits"] and n<5:
            S.append(f"- [{k} open #{o['pr']}] {o['title']} (hits: {', '.join(o['hits'])})"); n+=1
S.append("")
S.append(f"**Next-sweep watermark:** fc main `{fc['latest_main_sha'][:12]}`, latest merged PR {wm['repos']['fc']['latest_merged_pr']}, latest open PR {fc['latest_open_pr']}, open {fc['total_open_prs']} | atlas main `{str(at['latest_main_sha'])[:12]}`, latest open PR {at['latest_open_pr']}, open {at['total_open_prs']} @ {gen}")
open(os.path.join(OUT,"LATEST_DELTA_SUMMARY.md"),"w").write("\n".join(S))
print("\n".join(S))
