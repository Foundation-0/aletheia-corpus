import json, subprocess, datetime

def gh(arg):
    r = subprocess.run(["gh","api",arg], capture_output=True, text=True, timeout=60)
    return json.loads(r.stdout) if r.returncode==0 else {}

d = json.load(open("delta_raw.json"))
now = d["generated"]

# true latest PR number per repo (any state, created desc)
for key, repo in (("fc","google-deepmind/formal-conjectures"),("atlas","facebookresearch/atlas-lean")):
    s = gh(f"search/issues?q=repo:{repo}+is:pr&sort=created&order=desc&per_page=1")
    d[key]["latest_pr_num_any"] = s.get("items",[{}])[0].get("number")

wm = {"baseline": d["baseline"], "generated": now, "repos": {}}
for key in ("fc","atlas"):
    r = d[key]
    wm["repos"][key] = {
        "repo": r["repo"],
        "latest_main_sha": r["main"][0]["sha"] if isinstance(r["main"], list) and r["main"] else None,
        "latest_merged_pr": max([p["num"] for p in r["merged_since_baseline"]], default=None),
        "latest_open_pr": r.get("latest_pr_num_any") or r["latest_open_pr_num"],
        "total_open_prs": r["total_open_prs"],
        "timestamp": now,
    }
json.dump(wm, open("fc_atlas_watermark.json","w"), indent=2)

fc, at = d["fc"], d["atlas"]
alerts = d["alerts"]
target_hits = [a for a in alerts if a["targets"]]

def row(item):
    return f"| {item['repo']} | {item['type']} | {item['ref']} | {', '.join(item['keywords']) or '-'} | {item['msg'][:80]} |"

merged_rows = []
for key in ("fc","atlas"):
    for p in d[key]["merged_since_baseline"]:
        merged_rows.append(f"| {key} | #{p['num']} | {p['title'][:70]} | {p['author']} | {p['merged_at']} |")

new_open = []
for key in ("fc","atlas"):
    for p in d[key]["open_prs_sample"]:
        if p["created_at"] >= d["baseline"]:
            new_open.append((key, p))
new_open.sort(key=lambda x: x[1]["created_at"], reverse=True)

report = f"""# LATEST DELTA REPORT — formal-conjectures & atlas-lean
Generated: {now} | Baseline: {d['baseline']}

## Counts
| Repo | New commits on main | Newly merged PRs | Total open PRs (prev) | Delta |
|---|---|---|---|---|
| formal-conjectures | {len(fc['commits_since_baseline'])} | {len(fc['merged_since_baseline'])} | 1798 -> {fc['total_open_prs']} | {fc['total_open_prs']-1798:+d} |
| atlas-lean | {len(at['commits_since_baseline'])} | {len(at['merged_since_baseline'])} | 23493 -> {at['total_open_prs']} | {at['total_open_prs']-23493:+d} |

fc main SHA unchanged: {wm['repos']['fc']['latest_main_sha'][:12]}; atlas main SHA unchanged: {wm['repos']['atlas']['latest_main_sha'][:12]}.

## Collision Alerts (Erdos targets #151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082)
**{len(target_hits)} target-ID collisions.** Keyword-only signals: {len(alerts)-len(target_hits)} (mostly open PR titles; none reference our target issue numbers).

| Repo | Type | Ref | Keywords | Title |
|---|---|---|---|---|
{chr(10).join(row(a) for a in alerts) or '| - | - | - | - | No alerts |'}

## Newly merged PRs since baseline
| Repo | PR | Title | Author | Merged at |
|---|---|---|---|---|
{chr(10).join(merged_rows) or '| - | - | - | - | - |'}

## New commits on main
None on either repo since baseline (main SHAs unchanged).

## Newly opened PRs since baseline (top {min(20,len(new_open))} of {len(new_open)})
| Repo | PR | Title | Created |
|---|---|---|---|
{chr(10).join(f"| {k} | #{p['num']} | {p['title'][:70]} | {p['created_at']} |" for k,p in new_open[:20]) or '| - | - | - | - |'}

## Open PR velocity
- formal-conjectures: 1798 -> {fc['total_open_prs']} ({fc['total_open_prs']-1798:+d} in ~2h)
- atlas-lean: 23493 -> {at['total_open_prs']} ({at['total_open_prs']-23493:+d} in ~2h)

## Next-sweep watermark
See fc_atlas_watermark.json (generated {now}).
"""
open("LATEST_DELTA_REPORT.md","w").write(report)

top = []
for key in ("fc","atlas"):
    for p in d[key]["merged_since_baseline"]:
        top.append(f"- **[{key}] merged #{p['num']}** {p['title']} (@{p['author']}, {p['merged_at']})")
for a in alerts[:7]:
    top.append(f"- **[{a['repo']} {a['type']} {a['ref']}]** {a['msg'][:90]} (kw: {', '.join(a['keywords'])})")
for k,p in new_open[:3]:
    top.append(f"- **[{k} new open #{p['num']}]** {p['title'][:90]}")

summary = f"""# DELTA SUMMARY — {now}
Baseline: {d['baseline']} (~2h window)

## Exact counts
- formal-conjectures: **0** new commits, **0** newly merged PRs, **{len([1 for p in fc['open_prs_sample'] if p['created_at']>=d['baseline']])}+** new open PRs (sampled); open PRs 1798 -> **{fc['total_open_prs']}** ({fc['total_open_prs']-1798:+d})
- atlas-lean: **0** new commits, **{len(at['merged_since_baseline'])}** newly merged PRs (#59839, #59971, #60092), new open PRs in sample: {len([1 for p in at['open_prs_sample'] if p['created_at']>=d['baseline']])}; open PRs 23493 -> **{at['total_open_prs']}** ({at['total_open_prs']-23493:+d})

## Collision Alerts
**0 Erdős target collisions** (#151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082 untouched).
{len(alerts)} keyword-level signals, all open-PR titles on atlas-lean (lattice/gaussian/farey/bell/resistance/matrix-multiplication/catalan/riesz) — none reference target issue numbers; mostly generic math keywords, low signal.

## Top high-signal items
{chr(10).join(top[:10])}

## Next-sweep watermark
- fc main `{wm['repos']['fc']['latest_main_sha'][:12]}`, latest PR #{wm['repos']['fc']['latest_open_pr']}, open {fc['total_open_prs']}
- atlas main `{wm['repos']['atlas']['latest_main_sha'][:12]}`, latest PR #{wm['repos']['atlas']['latest_open_pr']}, open {at['total_open_prs']}
- Recorded in fc_atlas_watermark.json at {now}
"""
open("LATEST_DELTA_SUMMARY.md","w").write(summary)
print("watermark:", json.dumps(wm["repos"], indent=1))
print("new_open counts: fc", len([1 for p in fc['open_prs_sample'] if p['created_at']>=d['baseline']]), "atlas", len([1 for p in at['open_prs_sample'] if p['created_at']>=d['baseline']]))
print("files written")
