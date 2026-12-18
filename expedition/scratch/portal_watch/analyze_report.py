#!/usr/bin/env python3
"""LPI-140 delta analysis: collision scan, watermark update, reports."""
import json, subprocess, re
from datetime import datetime, timezone

D = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
raw = json.load(open(f"{D}/delta_raw.json"))
wm = json.load(open(f"{D}/fc_atlas_watermark.json"))
BASELINE = raw["baseline"]; NOW = raw["now"]

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = {
 "Bell numbers/Touchard/54767": ["bell","touchard","54767"],
 "Fuss-Catalan": ["fuss-catalan","fuss catalan"],
 "Supercongruences": ["supercongruence"],
 "600-cell/H4/spherical designs/kissing": ["600-cell","600 cell","spherical design","kissing","h_4","h4"],
 "Leech/E8/lattices/Banaszczyk/discrete Gaussian": ["leech","e8","lattice","banaszczyk","discrete gaussian"],
 "Schur complements/effective resistance/graphs": ["schur complement","effective resistance"],
 "Strassen/matrix mult/tensor rank": ["strassen","matrix multiplication","tensor rank"],
 "Kerr/relativity/Penrose/Hawking": ["kerr","penrose","hawking","relativity"],
 "Krawtchouk/Delsarte/trifference/Cerny": ["krawtchouk","delsarte","trifference","cerny","černý"],
 "Discrete harmonic/ISP/Fejer-Riesz": ["discrete harmonic","fejer","féjer","riesz","isp"],
 "Farey/Stern-Brocot/Dedekind/cont. fractions": ["farey","stern-brocot","stern brocot","dedekind","continued fraction"],
 "Ramsey/hypergraph transversals/Kneser": ["ramsey","hypergraph","transversal","kneser"],
}

# check atlas latest commit (sha changed but 0 commits since baseline)
atlas_latest = None
try:
    out = subprocess.run(["gh","api","repos/facebookresearch/atlas-lean/commits?per_page=3"],
                         capture_output=True, text=True).stdout
    cs = json.loads(out)
    atlas_latest = [{"sha": c["sha"][:12], "date": c["commit"]["committer"]["date"],
                     "msg": c["commit"]["message"][:120]} for c in cs]
except Exception as e:
    atlas_latest = f"ERR {e}"

def text_of(item, kind):
    if kind == "commit":
        return " ".join([item["message"], " ".join(item.get("files", []))])
    return " ".join([item["title"], item.get("body") or "", " ".join(item.get("labels", []))])

def scan(item, kind, repo_key):
    t = text_of(item, kind); tl = t.lower()
    hits = {"targets": [], "pillars": []}
    # target issue numbers
    pats = [r"#(\d+)"] if repo_key == "fc" else [r"(?:formal-conjectures|deepmind/formal-conjectures|\bfc\b)[/#:\s]*(\d+)"]
    pats.append(r"(?:formal-conjectures|deepmind/formal-conjectures)[/#:\s]*(\d+)")
    for p in pats:
        for m in re.finditer(p, t):
            n = int(m.group(1))
            if n in TARGETS: hits["targets"].append(n)
    if repo_key == "fc":
        for m in re.finditer(r"\b(\d{1,4})\b", t):
            n = int(m.group(1))
            if n in TARGETS and f"#{n}" in t: hits["targets"].append(n)
    hits["targets"] = sorted(set(hits["targets"]))
    for pillar, kws in PILLARS.items():
        for kw in kws:
            if kw in tl:
                hits["pillars"].append(pillar); break
    return hits

alerts, scored = [], []
for key in ("fc", " atlas".strip()):
    R = raw["repos"][key]
    repo_name = R.get("repo") or ("google-deepmind/formal-conjectures" if key=="fc" else "facebookresearch/atlas-lean")
    items = ([("commit", c) for c in R["commits"]] +
             [("merged", p) for p in R["merged"]] +
             [("open_new", p) for p in R["open_created"]] +
             [("open_upd", p) for p in R["open_updated"]])
    seen = set()
    for kind, it in items:
        idk = (kind, it.get("sha") or it["number"])
        if idk in seen: continue
        seen.add(idk)
        h = scan(it, kind, key)
        score = (100*len(h["targets"]) + 10*len(h["pillars"]) +
                 {"commit":3,"merged":5,"open_new":2,"open_upd":1}[kind])
        rec = {"repo": key, "kind": kind, "score": score, "hits": h, "item": it}
        scored.append(rec)
        if h["targets"]:
            alerts.append(rec)

scored.sort(key=lambda r: -r["score"])

# velocity
vel = {}
for key in ("fc","atlas"):
    old = wm["repos"][key]["total_open_prs"]; new = raw["repos"][key]["total_open"]
    vel[key] = {"old": old, "new": new, "delta": (new-old) if new is not None else None}

# watermark update
nwm = {"baseline": BASELINE, "generated": NOW, "repos": {}}
for key in ("fc","atlas"):
    R = raw["repos"][key]; old = wm["repos"][key]
    nwm["repos"][key] = {
        "repo": old["repo"],
        "latest_main_sha": R["latest_main_sha"] or old["latest_main_sha"],
        "latest_merged_pr": R["latest_merged_pr"] or old["latest_merged_pr"],
        "latest_open_pr": R["newest_open_pr"] or old["latest_open_pr"],
        "total_open_prs": R["total_open"] if R["total_open"] is not None else old["total_open_prs"],
        "timestamp": NOW}
json.dump(nwm, open(f"{D}/fc_atlas_watermark.json","w"), indent=2)

# ---- REPORT ----
def fmt_item(r):
    it = r["item"]
    if r["kind"] == "commit":
        return f"- [{r['repo']}] commit `{it['sha']}` {it['date']} by {it['author']}: {it['message'].splitlines()[0]}"
    return f"- [{r['repo']}] PR #{it['number']} ({r['kind']}) {it['title']} — {it['author']}"

lines = [f"# LPI-140 Delta Report — {NOW}", "",
 f"Baseline: `{BASELINE}` (previous sweep) | Window: ~{NOW} - {BASELINE}", "",
 "## Counts", "",
 f"- **fc** (google-deepmind/formal-conjectures): {len(raw['repos']['fc']['commits'])} new commits, {len(raw['repos']['fc']['merged'])} merged PRs, {len(raw['repos']['fc']['open_created'])} newly opened PRs, {len(raw['repos']['fc']['open_updated'])} open PRs updated; total open {vel['fc']['old']} -> {vel['fc']['new']} ({vel['fc']['delta']:+d})",
 f"- **atlas** (facebookresearch/atlas-lean): {len(raw['repos']['atlas']['commits'])} new commits (main sha moved {wm['repos']['atlas']['latest_main_sha']} -> {raw['repos']['atlas']['latest_main_sha']}; latest commits: {json.dumps(atlas_latest)}), {len(raw['repos']['atlas']['merged'])} merged PRs, {len(raw['repos']['atlas']['open_created'])} newly opened PRs, {len(raw['repos']['atlas']['open_updated'])} open PRs updated; total open {vel['atlas']['old']} -> {vel['atlas']['new']} ({vel['atlas']['delta']:+d})", "",
 "## COLLISION ALERTS (active Erdős targets)", ""]
if alerts:
    for a in alerts: lines.append(fmt_item(a) + f"  TARGETS: {a['hits']['targets']}")
else:
    lines.append("**None — 0 collisions with #151, #195, #243, #273, #311, #361, #600, #616, #628, #642, #644, #686, #1056, #1082.**")
lines += ["", "## Pillar Hits", ""]
pillar_hits = [r for r in scored if r["hits"]["pillars"]]
if pillar_hits:
    for r in pillar_hits[:40]:
        lines.append(fmt_item(r) + f"  PILLARS: {r['hits']['pillars']}")
else:
    lines.append("No pillar keyword hits.")
lines += ["", "## Top High-Signal Items", ""]
for r in scored[:25]:
    lines.append(fmt_item(r) + f"  (score {r['score']})")
lines += ["", "## Merged PRs (fc)", ""]
for p in raw["repos"]["fc"]["merged"]:
    lines.append(f"- PR #{p['number']}: {p['title']} — {p['author']} merged {p['merged_at']}")
lines += ["", "## New Commits (fc)", ""]
for c in raw["repos"]["fc"]["commits"]:
    lines.append(f"- `{c['sha']}` {c['date']} {c['author']}: {c['message'].splitlines()[0]}")
    for f in c["files"][:15]: lines.append(f"    - {f}")
lines += ["", "## Newest Open PRs", "",
 f"- fc newest: #{raw['repos']['fc']['newest_open_pr']}; atlas newest: #{raw['repos']['atlas']['newest_open_pr']}", "",
 "## Next-Sweep Watermark", "", "```json", json.dumps(nwm, indent=2), "```"]
open(f"{D}/LATEST_DELTA_REPORT.md","w").write("\n".join(lines))

# ---- SUMMARY (<=30 lines) ----
s = [f"# LPI-140 Delta Summary — {NOW}", "",
 f"Window since {BASELINE}", "",
 f"**Counts:** fc: {len(raw['repos']['fc']['commits'])} commits, {len(raw['repos']['fc']['merged'])} merged PRs, {len(raw['repos']['fc']['open_created'])} new open PRs | atlas: {len(raw['repos']['atlas']['commits'])} commits, {len(raw['repos']['atlas']['merged'])} merged PRs, {len(raw['repos']['atlas']['open_created'])} new open PRs",
 f"**Open PR velocity:** fc {vel['fc']['old']}→{vel['fc']['new']} ({vel['fc']['delta']:+d}) | atlas {vel['atlas']['old']}→{vel['atlas']['new']} ({vel['atlas']['delta']:+d}; vs 23,447 baseline: {raw['repos']['atlas']['total_open']-23447:+d})", "",
 "**Collision Alerts:** " + (f"{len(alerts)} — " + "; ".join(f"PR/commit {a['item'].get('number') or a['item'].get('sha')} targets {a['hits']['targets']}" for a in alerts) if alerts else "0 — no touches of #151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082"), "",
 "**Top 10 High-Signal:**", ""]
for r in scored[:10]:
    it = r["item"]
    name = f"`{it['sha']}`" if r["kind"]=="commit" else f"PR#{it['number']}"
    tag = f" [{r['hits']['targets']}]" if r["hits"]["targets"] else (f" [{len(r['hits']['pillars'])} pillar(s)]" if r["hits"]["pillars"] else "")
    s.append(f"{r['score']}. [{r['repo']}/{r['kind']}] {name} {it.get('title') or it['message'].splitlines()[0]}{tag}")
s += ["", "**Next-sweep watermark:** fc sha `" + nwm["repos"]["fc"]["latest_main_sha"] + "`, merged PR #" + str(nwm["repos"]["fc"]["latest_merged_pr"]) +
      ", open PR #" + str(nwm["repos"]["fc"]["latest_open_pr"]) + f", open={nwm['repos']['fc']['total_open_prs']} | atlas sha `" + nwm["repos"]["atlas"]["latest_main_sha"] +
      "`, merged PR #" + str(nwm["repos"]["atlas"]["latest_merged_pr"]) + ", open PR #" + str(nwm["repos"]["atlas"]["latest_open_pr"]) + f", open={nwm['repos']['atlas']['total_open_prs']} @ {NOW}"]
open(f"{D}/LATEST_DELTA_SUMMARY.md","w").write("\n".join(s))

print(f"ALERTS={len(alerts)} pillar_hits={len(pillar_hits)}")
print("SUMMARY:"); print("\n".join(s))
