import json
d = json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/_delta_raw.json"))
w = json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/fc_atlas_watermark.json"))
now = w["generated"]
B = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/"

lines = ["# LPI-140 Delta Report — " + now, ""]
for key, rd in d["repos"].items():
    lines += ["## " + key.upper() + " — " + w["repos"][key]["repo"], ""]
    lines.append("- New commits on main since baseline: **%d** (latest SHA `%s`)" % (len(rd["commits"]), rd["latest_main_sha"][:10]))
    lines.append("- Newly merged PRs: **%d** (latest #%s)" % (len(rd["merged_prs"]), rd["latest_merged_pr"]))
    lines.append("- Open PRs fetched: %d | Total open PRs: **%d** (latest #%s)" % (len(rd["open_prs"]), rd["total_open_prs"], rd["latest_open_pr"]))
    lines.append("")
    if rd["commits"]:
        lines.append("### Commits")
        for c in rd["commits"]:
            lines.append("- `%s` %s %s: %s" % (c["sha"][:8], c["date"], c["author"], c["message"]))
        lines.append("")
    if rd["merged_prs"]:
        lines.append("### Newly merged PRs")
        for p in rd["merged_prs"]:
            lines.append("- #%d %s %s: %s %s" % (p["number"], p["merged_at"], p["author"], p["title"], p["labels"]))
        lines.append("")
lines += ["## Collision Alerts (Erdos targets)", ""]
if d["collisions"]:
    lines += ["- %s" % c for c in d["collisions"]]
else:
    lines.append("- **NONE** — no commits/PRs touch active targets #151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082")
lines += ["", "## High-Signal Items (keyword matches)", ""]
for h in d["high_signal"]:
    lines.append("- [%s/%s] %s %s: %s — kw: %s" % (h["repo"], h["type"], h["ref"], h.get("date",""), h["title"], ",".join(h["keywords"])))
open(B + "LATEST_DELTA_REPORT.md", "w").write("\n".join(lines))

fc, at = d["repos"]["fc"], d["repos"]["atlas"]
prev_fc, prev_at = 2768, 27378
s = ["# LPI-140 Delta Summary — " + now, ""]
s.append("**Window:** since %s (~6h) | **Repos:** google-deepmind/formal-conjectures, facebookresearch/atlas-lean" % w["previous_generated"])
s.append("")
s.append("## Counts")
s.append("- formal-conjectures: %d new commits, %d newly merged PRs, %d open PRs updated; total open **%d** (was %d, Δ %+d)" % (len(fc["commits"]), len(fc["merged_prs"]), len(fc["open_prs"]), fc["total_open_prs"], prev_fc, fc["total_open_prs"]-prev_fc))
s.append("- atlas-lean: %d new commits, %d newly merged PRs, %d open PRs updated; total open **%d** (was %d, Δ %+d)" % (len(at["commits"]), len(at["merged_prs"]), len(at["open_prs"]), at["total_open_prs"], prev_at, at["total_open_prs"]-prev_at))
s.append("")
if d["collisions"]:
    s.append("## Collision Alerts: **%d** — %s" % (len(d["collisions"]), "; ".join("%s targets %s" % (c["ref"], c["targets"]) for c in d["collisions"])))
else:
    s.append("## Collision Alerts: **0** — no touches of active Erdős targets")
s.append("")
s.append("## Top High-Signal Items (first 10)")
for h in d["high_signal"][:10]:
    s.append("- [%s/%s] %s: %s" % (h["repo"][:2], h["type"], h["ref"], h["title"][:90]))
s.append("")
s.append("## Next-sweep watermark: `%s` | fc main `%s`, merged #%s, open #%s | atlas main `%s`, merged #%s, open #%s" % (
    now, w["repos"]["fc"]["latest_main_sha"][:10], w["repos"]["fc"]["latest_merged_pr"], w["repos"]["fc"]["latest_open_pr"],
    w["repos"]["atlas"]["latest_main_sha"][:10], w["repos"]["atlas"]["latest_merged_pr"], w["repos"]["atlas"]["latest_open_pr"]))
open(B + "LATEST_DELTA_SUMMARY.md", "w").write("\n".join(s))
print("\n".join(s))
