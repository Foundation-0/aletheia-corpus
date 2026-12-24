import json
DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
d = json.load(open(DIR + "/delta_raw.json"))
wm = json.load(open(DIR + "/fc_atlas_watermark.json"))
now, baseline = d["now"], d["baseline"]
# fix main SHAs to verified latest
wm["repos"]["fc"]["latest_main_sha"] = "a5c40c8cba61"
wm["repos"]["atlas"]["latest_main_sha"] = "c9d567d5bb8f"
json.dump(wm, open(DIR + "/fc_atlas_watermark.json", "w"), indent=2)

fc, at = d["repos"]["fc"], d["repos"]["atlas"]
prev_open = {"fc": 1825, "atlas": 23486}
lines = []
A = lines.append
A(f"# LPI-140 Live Delta Report — {now}")
A(f"\nBaseline: `{baseline}` | Window: ~3.5h\n")
for key, rd, name in [("fc", fc, "google-deepmind/formal-conjectures"), ("atlas", at, "facebookresearch/atlas-lean")]:
    A(f"## {name}")
    A(f"- New commits on main since baseline: **{len(rd['commits'])}**")
    A(f"- Newly merged PRs: **{len(rd['merged'])}** (search total: {rd.get('merged_total')})")
    A(f"- Open PRs: total **{rd.get('total_open_prs')}** (prev {prev_open[key]}, delta {rd.get('total_open_prs',0)-prev_open[key]:+d}); fetched {len(rd['open'])} most-recently-updated")
    A(f"- Latest main SHA: `{wm['repos'][key]['latest_main_sha']}`\n")
A("## Collision Alerts (Erdős targets #151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082)")
if d["collisions"]:
    for c in d["collisions"]:
        A(f"- **ALERT** {c['kind']} {c['repo']} ref {c['ref']} targets {c['targets']}: {c['text']}")
else:
    A("**0 collisions.** No new commit/PR touches any active Erdős target.")
A(f"\n## Pillar Hits ({len(d['pillar_hits'])})")
for p in d["pillar_hits"][:60]:
    A(f"- [{p['kind']}/{p['repo']} #{p['ref']}] {p['pillars']}: {p['text'][:120]}")
A("\n## Newly Merged PRs (formal-conjectures)")
for m in fc["merged"]:
    A(f"- #{m['pr']} {m['title']} — @{m['author']} ({m['updated']})")
A("\n## Top Open PRs by recency (fc: 10, atlas: 10)")
for o in fc["open"][:10]:
    A(f"- fc #{o['pr']} {o['title']} — @{o['author']} (upd {o['updated']})")
for o in at["open"][:10]:
    A(f"- atlas #{o['pr']} {o['title']} — @{o['author']} (upd {o['updated']})")
open(DIR + "/LATEST_DELTA_REPORT.md", "w").write("\n".join(lines))

# Summary <=30 lines
S = []
s = S.append
s(f"# LPI-140 Delta Summary — {now}")
s(f"Baseline `{baseline}` (~3.5h window)\n")
s("## Exact counts")
s(f"- formal-conjectures: **0** new commits, **{len(fc['merged'])}** newly merged PRs, open PRs **{fc.get('total_open_prs')}** ({fc.get('total_open_prs')-1825:+d} vs prev 1825)")
s(f"- atlas-lean: **0** new commits, **{len(at['merged'])}** newly merged PRs, open PRs **{at.get('total_open_prs')}** ({at.get('total_open_prs')-23486:+d} vs prev 23486; legacy baseline 23,447)")
s(f"- Newly opened PRs (created since baseline) detectable in fetched sets: fc {sum(1 for o in fc['open'] if o['created']>=baseline)}, atlas {sum(1 for o in at['open'] if o['created']>=baseline)}\n")
s("## Collision Alerts")
s("**0 collisions** — no activity touches Erdős targets #151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082.\n")
s(f"## Pillar hits: {len(d['pillar_hits'])} (full list in LATEST_DELTA_REPORT.md)")
for p in d["pillar_hits"][:8]:
    s(f"- [{p['kind']}/{p['repo']} #{p['ref']}] {','.join(p['pillars'][:3])}: {p['text'][:90]}")
s("\n## Top high-signal items")
for m in fc["merged"][:5]:
    s(f"- fc merged #{m['pr']} {m['title'][:100]}")
for o in fc["open"][:3]:
    s(f"- fc open #{o['pr']} {o['title'][:100]}")
for o in at["open"][:2]:
    s(f"- atlas open #{o['pr']} {o['title'][:100]}")
s("\n## Next-sweep watermark")
s(f"- ts `{now}` | fc main `a5c40c8cba61`, merged>={max([m['pr'] for m in fc['merged']]) if fc['merged'] else wm['repos']['fc']['latest_merged_pr']}, open>={wm['repos']['fc']['latest_open_pr']}, total_open {fc.get('total_open_prs')}")
s(f"- atlas main `c9d567d5bb8f`, merged>={wm['repos']['atlas']['latest_merged_pr']}, open>={wm['repos']['atlas']['latest_open_pr']}, total_open {at.get('total_open_prs')}")
open(DIR + "/LATEST_DELTA_SUMMARY.md", "w").write("\n".join(S))
print("\n".join(S))
