import json, subprocess, sys, re
from datetime import datetime, timezone

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
wm_path = BASE + "/fc_atlas_watermark.json"
wm = json.load(open(wm_path))
baseline = wm.get("last_sweep_baseline") or wm.get("baseline") or "2026-12-18T14:00:00Z"
now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
KEYWORDS = ["bell","54767","touchard","fuss","catalan","supercongru","600-cell","h4","spherical design","kissing","leech","e8","lattice","banaszczyk","gaussian","schur","resistance","strassen","matrix multiplication","tensor rank","kerr","penrose","hawking","krawtchouk","delsarte","trifference","cerny","černý","fejer","farey","stern","brocot","dedekind","continued fraction","ramsey","hypergraph","kneser","erdős","erdos"]

def gh(*args):
    r = subprocess.run(["gh","api",*args], capture_output=True, text=True)
    if r.returncode != 0:
        print("GH ERROR:", r.stderr[:500], file=sys.stderr); return None
    return json.loads(r.stdout)

def scan(text, prno=None):
    t = (text or "").lower()
    hits = [k for k in KEYWORDS if k in t]
    tgt = prno in TARGETS if prno else False
    m = re.findall(r'#(\d+)', text or "")
    tgt = tgt or any(int(x) in TARGETS for x in m)
    return hits, tgt

repos = {"fc":"google-deepmind/formal-conjectures", "atlas":"facebookresearch/atlas-lean"}
open_limit = {"fc":100, "atlas":200}
data = {}
for key, repo in repos.items():
    d = {}
    # commits on main since baseline
    commits = gh(f"repos/{repo}/commits?sha=main&per_page=40")
    d["commits"] = [{"sha":c["sha"][:12],"author":(c["commit"]["author"] or {}).get("name"),"date":c["commit"]["author"]["date"],"msg":c["commit"]["message"].split("\n")[0][:200]} for c in (commits or [])]
    new_commits = [c for c in d["commits"] if c["date"] > baseline]
    d["new_commits"] = new_commits
    # merged PRs
    prs = gh(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc&per_page=40") or []
    merged = [p for p in prs if p.get("merged_at") and p["merged_at"] > baseline]
    d["merged"] = [{"pr":p["number"],"title":p["title"][:150],"author":p["user"]["login"],"merged_at":p["merged_at"],"labels":[l["name"] for l in p.get("labels",[])]} for p in merged]
    # open PRs updated since baseline
    limit = open_limit[key]; pages = (limit+99)//100
    opened = []
    for pg in range(1, pages+1):
        batch = gh(f"repos/{repo}/pulls?state=open&sort=updated&direction=desc&per_page=100&page={pg}") or []
        opened += batch
        if len(batch) < 100: break
    opened = opened[:limit]
    d["open_total"] = gh(f"repos/{repo}/pulls?state=open&per_page=1") and None
    # total open count via link header is easier: use search
    sr = gh(f"search/issues?q=repo:{repo}+is:pr+is:open")
    d["open_total"] = sr.get("total_count") if sr else None
    d["open"] = [{"pr":p["number"],"title":p["title"][:150],"author":p["user"]["login"],"created_at":p["created_at"],"updated_at":p["updated_at"],"new":p["created_at"] > baseline} for p in opened if p["updated_at"] > baseline]
    d["new_opened"] = [p for p in d["open"] if p["new"]]
    data[key] = d

# collision scan
alerts = []
highsignal = []
for key, d in data.items():
    for c in d["new_commits"]:
        h,t = scan(c["msg"])
        if t: alerts.append(f"{key} commit {c['sha']} mentions target issue")
        if h: highsignal.append((key,"commit",c["sha"],c["msg"],h))
    for p in d["merged"]:
        h,t = scan(p["title"], p["pr"])
        if t: alerts.append(f"{key} PR #{p['pr']} ({p['title'][:80]}) touches Erdős target")
        if h or t: highsignal.append((key,"merged",p["pr"],p["title"],h))
    for p in d["open"]:
        h,t = scan(p["title"], p["pr"])
        if t: alerts.append(f"{key} open PR #{p['pr']} ({p['title'][:80]}) touches Erdős target")
        if h or t: highsignal.append((key,"open",p["pr"],p["title"],h))

# watermark update
for key, repo in repos.items():
    d = data[key]
    wm["repos"][key] = {
        "repo": repo,
        "latest_main_sha": d["commits"][0]["sha"] if d["commits"] else wm["repos"][key]["latest_main_sha"],
        "latest_merged_pr": max([p["pr"] for p in d["merged"]] + [wm["repos"][key]["latest_merged_pr"]]),
        "latest_open_pr": max([p["pr"] for p in d["open"]] + [wm["repos"][key]["latest_open_pr"]]),
        "total_open_prs": d["open_total"] or wm["repos"][key]["total_open_prs"],
        "timestamp": now,
    }
wm["baseline"] = baseline
wm["generated"] = now
wm["last_sweep_baseline"] = now
json.dump(wm, open(wm_path,"w"), indent=2)

report = {"baseline": baseline, "generated": now, "data": data, "alerts": alerts, "highsignal": highsignal}
json.dump(report, open(BASE+"/delta_raw.json","w"), indent=2)

prev_open = {"fc":1874, "atlas":23455}
lines = []
lines.append(f"# Delta Sweep Report — {now}\n")
lines.append(f"Baseline: `{baseline}`\n")
for key, repo in repos.items():
    d = data[key]
    lines.append(f"## {repo}\n")
    nc, nm, no = len(d['new_commits']), len(d['merged']), len(d['new_opened'])
    lines.append(f"- New commits on main since baseline: **{nc}**")
    lines.append(f"- Newly merged PRs: **{nm}**")
    lines.append(f"- Newly opened PRs (in updated list): **{no}**")
    lines.append(f"- Total open PRs: **{d['open_total']}** (prev {prev_open[key]}, delta {d['open_total']-prev_open[key] if d['open_total'] else 'n/a'})")
    lines.append(f"- Latest main SHA: `{d['commits'][0]['sha'] if d['commits'] else 'n/a'}`\n")
    if d["merged"]:
        lines.append("### Newly merged PRs")
        for p in d["merged"][:40]:
            lines.append(f"- #{p['pr']} {p['title']} (@{p['author']}, {p['merged_at']})")
        lines.append("")
    if d["new_opened"]:
        lines.append("### Newly opened PRs")
        for p in d["new_opened"][:50]:
            lines.append(f"- #{p['pr']} {p['title']} (@{p['author']}, {p['created_at']})")
        lines.append("")
lines.append("## Collision Alerts (Erdős targets)\n")
lines += [f"- {a}" for a in alerts] or ["- None"]
lines.append("")
lines.append("## High-Signal Keyword Matches\n")
for k,typ,ident,title,h in highsignal[:60]:
    lines.append(f"- [{key if False else k} {typ}] {ident}: {title[:120]} — {h}")
open(BASE+"/LATEST_DELTA_REPORT.md","w").write("\n".join(lines))

# summary
s = []
s.append(f"# Delta Summary — {now}\n")
s.append(f"Baseline: `{baseline}`\n")
for key, repo in repos.items():
    d = data[key]
    s.append(f"**{repo}**")
    s.append(f"- New commits: {len(d['new_commits'])} | Newly merged PRs: {len(d['merged'])} | Newly opened PRs: {len(d['new_opened'])}")
    s.append(f"- Open PRs total: {d['open_total']} (delta {d['open_total']-prev_open[key] if d['open_total'] else 'n/a'} vs {prev_open[key]})\n")
s.append(f"## Collision Alerts: {len(alerts)}")
s += [f"- {a}" for a in alerts] or ["- 0 — no target issues touched"]
s.append("\n## Top High-Signal Items")
for k,typ,ident,title,h in highsignal[:10]:
    s.append(f"- [{k} {typ}] {ident}: {title[:120]}")
s.append(f"\n## Next-sweep watermark: `{now}`")
open(BASE+"/LATEST_DELTA_SUMMARY.md","w").write("\n".join(s))
print(json.dumps({"commits":{k:len(v["new_commits"]) for k,v in data.items()},"merged":{k:len(v["merged"]) for k,v in data.items()},"new_opened":{k:len(v["new_opened"]) for k,v in data.items()},"open_total":{k:v["open_total"] for k,v in data.items()},"alerts":alerts,"highsignal_count":len(highsignal)}, indent=2))
