#!/usr/bin/env python3
"""LPI-140 delta sweep: formal-conjectures + atlas-lean."""
import json, subprocess, sys, re, urllib.parse
from datetime import datetime, timezone

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = BASE + "/fc_atlas_watermark.json"
REPOS = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}

with open(WM_PATH) as f:
    wm = json.load(f)
SINCE = wm["repos"]["fc"]["timestamp"]  # last sweep time
print(f"[delta-sweep] since={SINCE}", file=sys.stderr)

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLAR_PATTERNS = [
    r"bell number", r"54767", r"touchard", r"fuss.?catalan", r"supercongruence",
    r"600.cell", r"\bH_4\b", r"spherical design", r"kissing", r"leech", r"\bE_8\b",
    r"lattice", r"banaszczyk", r"gaussian", r"schur complement", r"effective resistance",
    r"strassen", r"matrix multipl", r"tensor rank", r"kerr", r"penrose", r"hawking",
    r"krawtchouk", r"delsarte", r"trifference", r"černý", r"cerny", r"fejér", r"fejer",
    r"farey", r"stern.brocot", r"dedekind", r"continued fraction", r"ramsey",
    r"hypergraph transversal", r"kneser", r"harmonic", r"fej",
]
PILLAR_RE = re.compile("|".join(PILLAR_PATTERNS), re.I)

def gh(*args):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} failed: {r.stderr[:300]}")
    return json.loads(r.stdout)

def since_param():
    return SINCE

def scan(text, prnum=None, kind=""):
    hits = []
    t = text or ""
    if prnum in TARGETS:
        hits.append(f"TARGET #{prnum}")
    m = PILLAR_RE.search(t)
    if m:
        hits.append(f"pillar:{m.group(0)}")
    # target refs in text like #151
    for mt in re.finditer(r"#(\d{1,4})\b", t):
        if int(mt.group(1)) in TARGETS:
            hits.append(f"refs-target:#{mt.group(1)}")
    return hits

report = {"since": SINCE, "repos": {}}
alerts = []
top = []  # (score, text)

def add_top(score, text):
    top.append((score, text))

for key, repo in REPOS.items():
    R = {"repo": repo}
    # 1. commits on main since baseline
    commits = gh(f"repos/{repo}/commits?sha=main&since={urllib.parse.quote(SINCE)}&per_page=40")
    R["commits"] = []
    for c in commits:
        msg = c["commit"]["message"].split("\n")[0]
        files = []
        try:
            det = gh(f"repos/{repo}/commits/{c['sha']}")
            files = [f["filename"] for f in det.get("files", [])]
        except Exception:
            pass
        blob = msg + " " + " ".join(files)
        hits = scan(blob, kind="commit")
        R["commits"].append({
            "sha": c["sha"][:12], "author": c["commit"]["author"]["name"],
            "date": c["commit"]["author"]["date"], "msg": msg, "files": files[:8], "hits": hits})
        if hits:
            alerts.append((key, "commit", c["sha"][:12], msg, hits))
        add_top(3 if hits else 1, f"[{key} commit {c['sha'][:8]}] {msg}")
    R["n_commits"] = len(commits)

    # 2. merged PRs since baseline (search API)
    q = f"repo:{repo} is:pr is:merged merged:>{SINCE}"
    try:
        sr = gh(f"search/issues?q={urllib.parse.quote(q)}&sort=updated&order=desc&per_page=40")
        R["merged_prs"] = [{"number": i["number"], "title": i["title"],
                            "merged_at": i.get("closed_at"), "user": i["user"]["login"]}
                           for i in sr["items"]]
        R["n_merged"] = sr["total_count"]
        for i in sr["items"]:
            hits = scan(i["title"], prnum=i["number"])
            if hits:
                alerts.append((key, "merged-pr", i["number"], i["title"], hits))
            add_top(3 if hits else 2, f"[{key} merged PR #{i['number']}] {i['title']}")
    except Exception as e:
        R["merged_prs"] = []; R["n_merged"] = f"ERR {e}"

    # 3. open PRs updated since baseline
    per = 100 if key == "fc" else 200
    q2 = f"repo:{repo} is:pr is:open updated:>{SINCE}"
    try:
        so = gh(f"search/issues?q={urllib.parse.quote(q2)}&sort=updated&order=desc&per_page={per}")
        R["open_updated"] = [{"number": i["number"], "title": i["title"],
                              "updated_at": i.get("updated_at"), "user": i["user"]["login"],
                              "created_at": i.get("created_at")}
                             for i in so["items"]]
        R["n_open_updated"] = so["total_count"]
        newly = [i for i in so["items"] if i.get("created_at", "") >= SINCE]
        R["n_newly_opened"] = len(newly)
        for i in so["items"]:
            hits = scan(i["title"], prnum=i["number"])
            if hits:
                alerts.append((key, "open-pr", i["number"], i["title"], hits))
            add_top(2 if i.get("created_at","") >= SINCE else 1, f"[{key} open PR #{i['number']}] {i['title']}")
    except Exception as e:
        R["open_updated"] = []; R["n_open_updated"] = f"ERR {e}"; R["n_newly_opened"] = "?"

    # 4. repo state: latest main sha, open PR count
    rinfo = gh(f"repos/{repo}")
    R["default_branch"] = rinfo["default_branch"]
    branch = gh(f"repos/{repo}/branches/{R['default_branch']}")
    R["latest_main_sha"] = branch["commit"]["sha"]
    R["total_open_prs"] = rinfo["open_issues_count"]  # includes issues; refine below
    # proper open PR count via search
    try:
        cnt = gh(f"search/issues?q={urllib.parse.quote(f'repo:{repo} is:pr is:open')}&per_page=1")
        R["total_open_prs"] = cnt["total_count"]
    except Exception:
        pass
    # latest merged & open PR numbers
    try:
        m = gh(f"search/issues?q={urllib.parse.quote(f'repo:{repo} is:pr is:merged')}&sort=updated&order=desc&per_page=1")
        R["latest_merged_pr"] = m["items"][0]["number"] if m["items"] else None
    except Exception:
        R["latest_merged_pr"] = None
    try:
        o = gh(f"search/issues?q={urllib.parse.quote(f'repo:{repo} is:pr is:open')}&sort=created&order=desc&per_page=1")
        R["latest_open_pr"] = o["items"][0]["number"] if o["items"] else None
    except Exception:
        R["latest_open_pr"] = None
    report["repos"][key] = R

now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# ---- watermark update ----
for key in REPOS:
    R = report["repos"][key]
    wm["repos"][key].update({
        "latest_main_sha": R["latest_main_sha"],
        "latest_merged_pr": R.get("latest_merged_pr") or wm["repos"][key].get("latest_merged_pr"),
        "latest_open_pr": R.get("latest_open_pr") or wm["repos"][key].get("latest_open_pr"),
        "total_open_prs": R.get("total_open_prs"),
        "timestamp": now,
    })
wm["previous_generated"] = wm["repos"]["fc"]["timestamp"] if False else wm.get("generated")
wm["generated"] = now
wm["baseline"] = SINCE
with open(WM_PATH, "w") as f:
    json.dump(wm, f, indent=2)

# ---- delta report ----
with open(BASE + "/LATEST_DELTA_REPORT.md", "w") as f:
    f.write(f"# LPI-140 Delta Report — generated {now}\n\nSince baseline: `{SINCE}`\n\n")
    f.write(f"## Collision Alerts ({len(alerts)})\n\n")
    for a in alerts:
        f.write(f"- **{a[0]} {a[1]} {a[2]}**: {a[3]} — hits: {a[4]}\n")
    if not alerts:
        f.write("- None\n")
    for key in REPOS:
        R = report["repos"][key]
        f.write(f"\n## {R['repo']}\n\n")
        f.write(f"- new commits on main: {R['n_commits']}\n- merged PRs since baseline: {R['n_merged']}\n")
        f.write(f"- open PRs updated since baseline: {R['n_open_updated']} (newly opened: {R['n_newly_opened']})\n")
        f.write(f"- total open PRs: {R['total_open_prs']} | latest main SHA: {R['latest_main_sha'][:12]}\n")
        f.write(f"- latest merged PR: {R.get('latest_merged_pr')} | latest open PR: {R.get('latest_open_pr')}\n\n")
        f.write("### New commits\n\n")
        for c in R["commits"]:
            f.write(f"- `{c['sha']}` {c['date']} {c['author']}: {c['msg']}" + (f" — HITS {c['hits']}" if c["hits"] else "") + "\n")
        f.write("\n### Merged PRs\n\n")
        for p in R.get("merged_prs", []):
            f.write(f"- #{p['number']} {p['title']} (@{p['user']}, {p['merged_at']})\n")
        f.write("\n### Open PRs updated since baseline\n\n")
        for p in R.get("open_updated", []):
            f.write(f"- #{p['number']} {p['title']} (@{p['user']}, updated {p['updated_at']}, created {p['created_at']})\n")

# ---- summary ----
top.sort(key=lambda x: -x[0])
with open(BASE + "/LATEST_DELTA_SUMMARY.md", "w") as f:
    f.write(f"# LPI-140 Delta Summary — {now}\n\nSince: `{SINCE}`\n\n")
    fc, at = report["repos"]["fc"], report["repos"]["atlas"]
    f.write("## Counts\n\n")
    f.write(f"- formal-conjectures: {fc['n_commits']} new commits, {fc['n_merged']} merged PRs, {fc['n_newly_opened']} newly opened PRs ({fc['n_open_updated']} open PRs updated), total open {fc['total_open_prs']}\n")
    f.write(f"- atlas-lean: {at['n_commits']} new commits, {at['n_merged']} merged PRs, {at['n_newly_opened']} newly opened PRs ({at['n_open_updated']} open PRs updated), total open {at['total_open_prs']} (baseline 24068)\n\n")
    f.write(f"## Collision Alerts ({len(alerts)})\n\n")
    for a in alerts:
        f.write(f"- **{a[0]} {a[1]} #{a[2]}**: {a[3]} -> {a[4]}\n")
    if not alerts:
        f.write("- 0 — no collisions with active Erdős targets or pillars\n")
    f.write("\n## Top High-Signal Items\n\n")
    for s, t in top[:10]:
        f.write(f"- {t}\n")
    f.write(f"\n## Next-sweep watermark\n\n```json\n{json.dumps({k: {kk: wm['repos'][k][kk] for kk in ('latest_main_sha','latest_merged_pr','latest_open_pr','total_open_prs','timestamp')} for k in REPOS}, indent=2)}\n```\n")

print(json.dumps({"now": now, "alerts": len(alerts),
                  "fc": {k: report["repos"]["fc"].get(k) for k in ("n_commits","n_merged","n_open_updated","n_newly_opened","total_open_prs")},
                  "atlas": {k: report["repos"]["atlas"].get(k) for k in ("n_commits","n_merged","n_open_updated","n_newly_opened","total_open_prs")}}, indent=2))
