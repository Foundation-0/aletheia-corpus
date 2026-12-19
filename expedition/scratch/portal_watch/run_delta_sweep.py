import json, subprocess, re, os, sys
from datetime import datetime, timezone

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = os.path.join(BASE, "fc_atlas_watermark.json")
DEFAULT_BASELINE = "2026-12-18T14:00:00Z"
ATLAS_PRIOR_OPEN_BASELINE = 23447

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = [
    ("Bell/Touchard/54767", r"bell|touchard|54767"),
    ("Fuss-Catalan", r"fuss|catalan"),
    ("supercongruences", r"supercongruence"),
    ("600-cell/H4/designs/kissing", r"600[- ]cell|\bH_?4\b|spherical design|kissing number"),
    ("Leech/E8/lattices/Banaszczyk", r"leech|\bE_?8\b|lattice|banaszczyk|discrete gaussian"),
    ("Schur/resistance/graphs", r"schur|effective resistance"),
    ("Strassen/matmul/tensor rank", r"strassen|matrix multiplication|tensor rank"),
    ("Kerr/Penrose/Hawking", r"kerr|penrose|hawking|relativity"),
    ("Krawtchouk/Delsarte/Cerny", r"krawtchouk|delsarte|trifference|cerny|černý"),
    ("Fejer-Riesz/harmonic", r"fejer|fejér|riesz|discrete harmonic"),
    ("Farey/Stern-Brocot/Dedekind", r"farey|stern.?brocot|dedekind|continued fraction"),
    ("Ramsey/hypergraph/Kneser", r"ramsey|hypergraph|kneser|transversal"),
]
PILLAR_RES = [(name, re.compile(pat, re.I)) for name, pat in PILLARS]
REF_RE = re.compile(r"#(\d+)")

REPOS = {
    "fc": {"full": "google-deepmind/formal-conjectures", "open_per_page": 100, "open_pages": 1},
    "atlas": {"full": "facebookresearch/atlas-lean", "open_per_page": 100, "open_pages": 2},
}

def gh(*args):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {' '.join(args)} :: {r.stderr.strip()[:300]}")
    return json.loads(r.stdout)

def parse(ts):
    return datetime.fromisoformat(ts.replace("Z", "+00:00"))

def now_utc():
    return datetime.now(timezone.utc)

def analyze_text(text):
    """Return (target_hits, pillar_hits) for a text blob."""
    refs = {int(m) for m in REF_RE.findall(text or "")}
    t_hits = sorted(refs & TARGETS)
    p_hits = [name for name, rx in PILLAR_RES if rx.search(text or "")]
    return t_hits, p_hits

# ---------- load previous watermark ----------
try:
    with open(WM_PATH) as f:
        wm = json.load(f)
except Exception:
    wm = {}
prev_repos = wm.get("repos", {}) if isinstance(wm, dict) else {}

now = now_utc()
now_iso = now.strftime("%Y-%m-%dT%H:%M:%SZ")

data = {k: {"errors": []} for k in REPOS}
high_signal = []   # (score, repo, kind, ref, title, detail)
collisions = []    # target hits

for key, cfg in REPOS.items():
    full = cfg["full"]
    prev = prev_repos.get(key, {})
    since_str = prev.get("timestamp") or wm.get("baseline") or DEFAULT_BASELINE
    since = parse(since_str)
    d = data[key]
    d["repo"] = full
    d["since"] = since_str

    # ---- 1. commits on main (latest 40, filter since baseline) ----
    try:
        commits = gh(f"repos/{full}/commits?sha=main&per_page=40")
        new_commits = []
        for c in commits:
            cdate = parse(c["commit"]["author"]["date"] or c["commit"]["committer"]["date"])
            if cdate < since:
                continue
            msg = c["commit"]["message"]
            first_line = msg.splitlines()[0] if msg else ""
            t_hits, p_hits = analyze_text(msg)
            entry = {
                "sha": c["sha"], "short": c["sha"][:8],
                "author": (c["commit"]["author"] or {}).get("name") or (c.get("author") or {}).get("login"),
                "date": c["commit"]["author"]["date"],
                "message": first_line, "targets": t_hits, "pillars": p_hits,
            }
            new_commits.append(entry)
            if t_hits or p_hits:
                score = 100 if t_hits else 50
                high_signal.append((score, key, "commit", entry["short"], first_line,
                                    f"targets={t_hits} pillars={p_hits}"))
                if t_hits:
                    collisions.append((key, "commit", entry["short"], first_line, t_hits))
                # fetch touched files for flagged commits
                try:
                    det = gh(f"repos/{full}/commits/{c['sha']}")
                    entry["files"] = [f["filename"] for f in det.get("files", [])][:20]
                except Exception as e:
                    entry["files"] = []
                    d["errors"].append(f"commit files {c['sha'][:8]}: {e}")
        new_commits.sort(key=lambda e: e["date"], reverse=True)
        d["commits"] = new_commits
        d["latest_main_sha"] = commits[0]["sha"] if commits else prev.get("latest_main_sha")
    except Exception as e:
        d["errors"].append(f"commits: {e}")

    # ---- 2. recently merged PRs since baseline ----
    try:
        res = gh("--method", "GET", "search/issues", "-f", f"q=repo:{full} is:pr is:merged merged:>{since_str}",
                 "-f", "sort=updated", "-f", "order=desc", "-f", "per_page=40")
        merged = []
        for it in res.get("items", []):
            pr = it.get("pull_request", {})
            merged_at = pr.get("merged_at")
            if not merged_at or parse(merged_at) < since:
                continue
            labels = [l["name"] for l in it.get("labels", [])]
            t_hits, p_hits = analyze_text(it["title"])
            entry = {"number": it["number"], "title": it["title"],
                     "author": (it.get("user") or {}).get("login"),
                     "merged_at": merged_at, "labels": labels,
                     "targets": t_hits, "pillars": p_hits}
            merged.append(entry)
            if t_hits or p_hits:
                score = 100 if t_hits else 50
                high_signal.append((score, key, "merged_pr", f"#{it['number']}", it["title"],
                                    f"merged_at={merged_at} labels={labels} targets={t_hits} pillars={p_hits}"))
                if t_hits:
                    collisions.append((key, "merged_pr", f"#{it['number']}", it["title"], t_hits))
        merged.sort(key=lambda e: e["merged_at"], reverse=True)
        d["merged"] = merged
        d["latest_merged_pr"] = merged[0]["number"] if merged else prev.get("latest_merged_pr")
    except Exception as e:
        d["errors"].append(f"merged: {e}")

    # ---- 3. open PRs (updated desc) + total count ----
    try:
        open_prs = []
        for page in range(1, cfg["open_pages"] + 1):
            batch = gh(f"repos/{full}/pulls?state=open&sort=updated&direction=desc&per_page={cfg['open_per_page']}&page={page}")
            if not batch:
                break
            open_prs.extend(batch)
        newly_opened, newly_updated = [], []
        max_open_num = prev.get("latest_open_pr", 0)
        for pr in open_prs:
            created = pr["created_at"]; updated = pr["updated_at"]
            max_open_num = max(max_open_num, pr["number"])
            t_hits, p_hits = analyze_text(pr["title"])
            base = {"number": pr["number"], "title": pr["title"],
                    "author": (pr.get("user") or {}).get("login"),
                    "created_at": created, "updated_at": updated,
                    "targets": t_hits, "pillars": p_hits}
            if parse(created) >= since:
                newly_opened.append(base)
            elif parse(updated) >= since:
                newly_updated.append(base)
            if (parse(created) >= since or parse(updated) >= since) and (t_hits or p_hits):
                score = 100 if t_hits else 50
                high_signal.append((score, key, "open_pr", f"#{pr['number']}", pr["title"],
                                    f"created={created} updated={updated} targets={t_hits} pillars={p_hits}"))
                if t_hits:
                    collisions.append((key, "open_pr", f"#{pr['number']}", pr["title"], t_hits))
        newly_opened.sort(key=lambda e: e["created_at"], reverse=True)
        newly_updated.sort(key=lambda e: e["updated_at"], reverse=True)
        d["newly_opened"] = newly_opened
        d["newly_updated"] = newly_updated
        d["latest_open_pr"] = max_open_num
        # total open count
        cnt = gh("--method", "GET", "search/issues", "-f", f"q=repo:{full} is:pr is:open", "-f", "per_page=1")
        d["total_open_prs"] = cnt.get("total_count")
        prev_total = prev.get("total_open_prs")
        if prev_total is None and key == "atlas":
            prev_total = ATLAS_PRIOR_OPEN_BASELINE
        d["prev_total_open_prs"] = prev_total
        d["open_velocity"] = (d["total_open_prs"] - prev_total) if prev_total is not None else None
    except Exception as e:
        d["errors"].append(f"open: {e}")

# ---------- update watermark ----------
for key in REPOS:
    if data[key].get("errors"):
        print(f"ERRORS {key}: {data[key]['errors']}", file=sys.stderr)
new_wm = {"baseline": wm.get("baseline", DEFAULT_BASELINE), "generated": now_iso, "repos": {}}
for key, cfg in REPOS.items():
    d = data[key]
    if d.get("total_open_prs") is None and key in prev_repos:
        new_wm["repos"][key] = prev_repos[key]  # keep previous entry if open-PR scan failed
        continue
    new_wm["repos"][key] = {
        "repo": cfg["full"],
        "latest_main_sha": d.get("latest_main_sha"),
        "latest_merged_pr": d.get("latest_merged_pr"),
        "latest_open_pr": d.get("latest_open_pr"),
        "total_open_prs": d.get("total_open_prs"),
        "timestamp": now_iso,
    }
with open(WM_PATH, "w") as f:
    json.dump(new_wm, f, indent=2)

# ---------- detailed report ----------
lines = []
lines.append(f"# LATEST DELTA REPORT — {now_iso}")
lines.append("")
for key, cfg in REPOS.items():
    d = data[key]
    lines.append(f"## {cfg['full']} (baseline since {d.get('since')})")
    lines.append("")
    if d.get("errors"):
        lines.append("Errors: " + " | ".join(d["errors"]))
        lines.append("")
    lines.append(f"- New commits on main since baseline: {len(d.get('commits', []))}")
    for c in d.get("commits", []):
        flag = ""
        if c.get("targets"): flag += f"  [TARGETS {c['targets']}]"
        if c.get("pillars"): flag += f"  [PILLARS {c['pillars']}]"
        lines.append(f"  - `{c['short']}` {c['date']} {c['author']}: {c['message']}{flag}")
        for fn in c.get("files", []) or []:
            lines.append(f"      file: {fn}")
    lines.append("")
    lines.append(f"- Newly merged PRs since baseline: {len(d.get('merged', []))}")
    for m in d.get("merged", []):
        flag = ""
        if m.get("targets"): flag += f"  [TARGETS {m['targets']}]"
        if m.get("pillars"): flag += f"  [PILLARS {m['pillars']}]"
        lines.append(f"  - #{m['number']} {m['merged_at']} @{m['author']}: {m['title']}{flag} labels={m['labels']}")
    lines.append("")
    lines.append(f"- Newly opened PRs since baseline: {len(d.get('newly_opened', []))}")
    for p in d.get("newly_opened", []):
        flag = " [TARGETS %s]" % p["targets"] if p.get("targets") else ""
        lines.append(f"  - #{p['number']} {p['created_at']} @{p['author']}: {p['title']}{flag}")
    lines.append("")
    lines.append(f"- Updated open PRs since baseline (top 40 of {len(d.get('newly_updated', []))}):")
    for p in d.get("newly_updated", [])[:40]:
        flag = " [TARGETS %s]" % p["targets"] if p.get("targets") else ""
        lines.append(f"  - #{p['number']} upd {p['updated_at']} @{p['author']}: {p['title']}{flag}")
    lines.append("")
    vel = d.get('open_velocity')
    vel_s = f"{vel:+}" if vel is not None else "n/a"
    lines.append(f"- Total open PRs: {d.get('total_open_prs')} (prev {d.get('prev_total_open_prs')}, velocity {vel_s})")
    lines.append("")
lines.append("## Collision Alerts (Erdos targets)")
if collisions:
    for col in collisions:
        lines.append(f"  - {col[0]} {col[1]} {col[2]}: {col[3]} targets={col[4]}")
else:
    lines.append("  - NONE")
lines.append("")
lines.append("## High-Signal Items (targets + pillars)")
high_signal.sort(key=lambda x: -x[0])
for hs in high_signal:
    lines.append(f"  - [{hs[0]}] {hs[1]} {hs[2]} {hs[3]}: {hs[4]} :: {hs[5]}")
with open(os.path.join(BASE, "LATEST_DELTA_REPORT.md"), "w") as f:
    f.write("\n".join(lines) + "\n")

# ---------- executive summary (<=30 lines) ----------
s = []
s.append(f"# DELTA SUMMARY — {now_iso} (since {min(d.get('since') for d in data.values())})")
s.append("")
tot_c = sum(len(data[k].get("commits", [])) for k in REPOS)
tot_m = sum(len(data[k].get("merged", [])) for k in REPOS)
tot_o = sum(len(data[k].get("newly_opened", [])) for k in REPOS)
s.append(f"Counts: {tot_c} new main commits | {tot_m} newly merged PRs | {tot_o} newly opened PRs")
for k in REPOS:
    d = data[k]
    vel = d.get('open_velocity')
    vel_s = f"{vel:+}" if vel is not None else "n/a"
    s.append(f"  {k}: commits={len(d.get('commits', []))} merged={len(d.get('merged', []))} "
             f"opened={len(d.get('newly_opened', []))} updated={len(d.get('newly_updated', []))} "
             f"open_total={d.get('total_open_prs')} velocity={vel_s}")
s.append("")
s.append(f"Collision Alerts (Erdos targets): {len(collisions)}")
for col in collisions:
    s.append(f"  ALERT {col[0]} {col[1]} {col[2]}: {col[3]} -> targets {col[4]}")
if not collisions:
    s.append("  NONE")
s.append("")
s.append("Top high-signal items:")
for hs in high_signal[:10]:
    s.append(f"  - {hs[1]} {hs[2]} {hs[3]}: {hs[4][:110]}")
if not high_signal:
    s.append("  (none)")
s.append("")
s.append(f"Next-sweep watermark: {now_iso}")
for k in REPOS:
    d = data[k]
    s.append(f"  {k}: main={str(d.get('latest_main_sha'))[:8]} merged_pr={d.get('latest_merged_pr')} "
             f"open_pr={d.get('latest_open_pr')} open_total={d.get('total_open_prs')}")
summary = "\n".join(s) + "\n"
with open(os.path.join(BASE, "LATEST_DELTA_SUMMARY.md"), "w") as f:
    f.write(summary)

print(summary)
print("SUMMARY_LINES:", len(s))
print("REPORT_LINES:", len(lines))
