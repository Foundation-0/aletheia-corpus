#!/usr/bin/env python3
"""LPI-140 delta sweep: formal-conjectures + atlas-lean. Batches all gh api calls."""
import json, subprocess, re, sys, os
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

W_DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = os.path.join(W_DIR, "fc_atlas_watermark.json")

DEFAULT_BASE = "2026-12-18T14:00:00Z"
try:
    wm_old = json.load(open(WM_PATH))
    BASE = wm_old.get("generated") or wm_old.get("baseline") or DEFAULT_BASE
except Exception:
    wm_old = {"repos": {}}
    BASE = DEFAULT_BASE
NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

REPOS = {"fc": "google-deepmind/formal-conjectures", "atlas": "facebookresearch/atlas-lean"}
OPEN_CAP = {"fc": 100, "atlas": 200}

TARGETS = [151,195,243,273,311,361,600,616,628,642,644,686,1056,1082]
TARGET_RE = re.compile(r"#(" + "|".join(str(t) for t in TARGETS) + r")\b")
PILLARS = [
    "bell number","54767","touchard","fuss-catalan","fuss catalan","supercongruence",
    "600-cell","600 cell","h_4","h4","spherical design","kissing number","leech","e8","e_8",
    "lattice","banaszczyk","discrete gaussian","schur complement","effective resistance",
    "strassen","matrix multiplication","tensor rank","kerr","penrose","hawking mass","relativity",
    "krawtchouk","delsarte","trifference","cerny","černý","fejer","fejér","riesz","farey",
    "stern-brocot","stern brocot","dedekind","continued fraction","ramsey","hypergraph",
    "kneser","transversal",
]

def gh(endpoint, **params):
    url = "https://api.github.com" + endpoint
    qs = "&".join(f"{k}={v}" for k, v in params.items())
    if qs:
        url += "?" + qs
    r = subprocess.run(["gh", "api", url], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        raise RuntimeError(f"gh api failed {endpoint}: {r.stderr[:200]}")
    return json.loads(r.stdout)

def search(q, per_page=100, page=1):
    from urllib.parse import quote
    return gh("/search/issues", q=quote(q), per_page=per_page, page=page,
              sort="updated", order="desc")

def scan_text(text):
    t = (text or "").lower()
    hits = [p for p in PILLARS if p in t]
    tgt = sorted(set(int(m) for m in TARGET_RE.findall(text or "")))
    return hits, tgt

def pr_rec(pr):
    return {
        "number": pr["number"], "title": pr["title"], "author": pr["user"]["login"],
        "state": pr["state"], "created_at": pr["created_at"], "updated_at": pr["updated_at"],
        "merged_at": (pr.get("pull_request") or {}).get("merged_at"),
        "labels": [l["name"] for l in pr.get("labels", [])],
        "body": (pr.get("body") or "")[:2000],
    }

report = {"base": BASE, "now": NOW, "repos": {}}
watermark = {"baseline": wm_old.get("baseline", BASE), "generated": NOW, "repos": {}}

for key, repo in REPOS.items():
    R = {"repo": repo}
    # 1) commits on main since baseline (up to 3 pages of 40)
    commits = []
    for page in (1, 2, 3):
        batch = gh(f"/repos/{repo}/commits", since=BASE, per_page=40, page=page, sha="main")
        commits.extend(batch)
        if len(batch) < 40:
            break
    # commit details (files) concurrently
    def cdetail(c):
        try:
            d = gh(f"/repos/{repo}/commits/{c['sha']}")
            return {"sha": c["sha"], "short": c["sha"][:10],
                    "author": (c.get("author") or {}).get("login") or (c["commit"].get("author") or {}).get("name"),
                    "date": c["commit"]["author"]["date"],
                    "message": c["commit"]["message"],
                    "files": [f["filename"] for f in d.get("files", [])]}
        except Exception as e:
            return {"sha": c["sha"], "short": c["sha"][:10], "error": str(e),
                    "message": c["commit"]["message"], "files": []}
    with ThreadPoolExecutor(16) as ex:
        commits = list(ex.map(cdetail, commits))
    R["commits"] = commits

    # 2) merged PRs since baseline
    merged = []
    for page in (1, 2):
        res = search(f"repo:{repo} is:pr is:merged merged:>={BASE}", per_page=100, page=page)
        merged.extend(res["items"])
        if len(res["items"]) < 100:
            break
    R["merged"] = [pr_rec(p) for p in merged[:40]]
    R["merged_total"] = len(merged)

    # 3) open PRs updated since baseline
    cap = OPEN_CAP[key]
    open_upd = []
    pages = (cap + 99) // 100
    for page in range(1, pages + 1):
        res = search(f"repo:{repo} is:pr is:open updated:>={BASE}", per_page=100, page=page)
        open_upd.extend(res["items"])
        if len(res["items"]) < 100:
            break
    R["open_updated"] = [pr_rec(p) for p in open_upd[:cap]]

    # 4) total open count
    res = search(f"repo:{repo} is:pr is:open", per_page=1)
    R["total_open"] = res["total_count"]
    R["total_open_prev"] = (wm_old.get("repos", {}).get(key, {}) or {}).get("total_open_prs")

    report["repos"][key] = R

    # watermark fields
    latest_main = commits[0]["sha"] if commits else (wm_old.get("repos", {}).get(key, {}) or {}).get("latest_main_sha")
    merged_sorted = sorted([m for m in R["merged"] if m["merged_at"]], key=lambda m: m["merged_at"])
    latest_merged = merged_sorted[-1]["number"] if merged_sorted else (wm_old.get("repos", {}).get(key, {}) or {}).get("latest_merged_pr")
    all_open_nums = [p["number"] for p in R["open_updated"]]
    latest_open = max(all_open_nums) if all_open_nums else (wm_old.get("repos", {}).get(key, {}) or {}).get("latest_open_pr")
    watermark["repos"][key] = {
        "repo": repo, "latest_main_sha": latest_main, "latest_merged_pr": latest_merged,
        "latest_open_pr": latest_open, "total_open_prs": R["total_open"], "timestamp": NOW,
    }

# ---- collision / high-signal scan ----
alerts, high_signal = [], []
for key, R in report["repos"].items():
    for c in R["commits"]:
        text = c["message"] + " " + " ".join(c.get("files", []))
        hits, tgt = scan_text(text)
        if tgt:
            alerts.append({"repo": key, "type": "commit", "id": c["short"], "targets": tgt, "msg": c["message"].splitlines()[0]})
        if hits:
            high_signal.append({"repo": key, "type": "commit", "id": c["short"], "date": c.get("date"), "hits": hits, "msg": c["message"].splitlines()[0]})
    for group in ("merged", "open_updated"):
        for p in R[group]:
            text = p["title"] + " " + p["body"]
            hits, tgt = scan_text(text)
            if tgt:
                alerts.append({"repo": key, "type": group, "id": p["number"], "targets": tgt, "title": p["title"]})
            if hits or group == "merged":
                high_signal.append({"repo": key, "type": group, "id": p["number"], "title": p["title"],
                                    "author": p["author"], "merged_at": p["merged_at"], "hits": hits,
                                    "labels": p["labels"]})

report["alerts"] = alerts
report["high_signal"] = high_signal

json.dump(report, open(os.path.join(W_DIR, "delta_raw.json"), "w"), indent=1)
json.dump(watermark, open(WM_PATH, "w"), indent=2)

# ---- LATEST_DELTA_REPORT.md ----
L = []
L.append(f"# LPI-140 Delta Report — {NOW}")
L.append(f"Baseline (since): `{BASE}`\n")
for key, R in report["repos"].items():
    L.append(f"## {R['repo']}")
    L.append(f"- New commits on main: **{len(R['commits'])}**")
    L.append(f"- Newly merged PRs: **{R['merged_total']}** (showing up to 40)")
    L.append(f"- Open PRs updated since baseline: **{len(R['open_updated'])}** (cap {OPEN_CAP[key]})")
    prev = R["total_open_prev"]
    delta = R["total_open"] - prev if isinstance(prev, int) else "n/a"
    L.append(f"- Total open PRs: **{R['total_open']}** (prev {prev}, delta {delta:+})" if isinstance(prev, int) else f"- Total open PRs: **{R['total_open']}**")
    L.append("")
    L.append("### New commits")
    for c in R["commits"]:
        L.append(f"- `{c['short']}` {c.get('date','?')} @{c.get('author','?')}: {c['message'].splitlines()[0]}")
        for f in c.get("files", [])[:8]:
            L.append(f"    - {f}")
    L.append("")
    L.append("### Newly merged PRs")
    for p in R["merged"]:
        L.append(f"- #{p['number']} [{p['merged_at']}] {p['title']} (@{p['author']}, labels: {', '.join(p['labels']) or 'none'})")
    L.append("")
    L.append("### Open PRs updated since baseline")
    for p in R["open_updated"]:
        L.append(f"- #{p['number']} (upd {p['updated_at']}, created {p['created_at']}) {p['title']} (@{p['author']})")
    L.append("")
L.append("## COLLISION ALERTS (Erdos targets)")
if alerts:
    for a in alerts:
        L.append(f"- **{a['repo']} {a['type']} {a['id']}** targets {a['targets']}: {a.get('msg') or a.get('title')}")
else:
    L.append("- None.")
L.append("")
L.append("## High-signal items (pillar keyword hits + all merged PRs)")
for h in high_signal:
    L.append(f"- [{h['repo']}] {h['type']} {h['id']}: {h.get('msg') or h.get('title')} (hits: {', '.join(h['hits']) or 'merged'})")
open(os.path.join(W_DIR, "LATEST_DELTA_REPORT.md"), "w").write("\n".join(L) + "\n")

# ---- LATEST_DELTA_SUMMARY.md (<=30 lines) ----
S = []
S.append(f"# LPI-140 Delta Summary — {NOW} (since {BASE})")
S.append("")
for key, R in report["repos"].items():
    prev = R["total_open_prev"]
    d = f" ({R['total_open']-prev:+d} vs prev)" if isinstance(prev, int) else ""
    S.append(f"- **{R['repo']}**: {len(R['commits'])} new commits, {R['merged_total']} newly merged PRs, {len(R['open_updated'])} open PRs updated, total open {R['total_open']}{d}")
S.append(f"- **Collision Alerts: {len(alerts)}**" + ("" if not alerts else " -> " + "; ".join(f"{a['repo']} {a['type']} {a['id']} targets {a['targets']}" for a in alerts)))
S.append("")
S.append("### Top high-signal (merged + pillar hits)")
for h in high_signal[:10]:
    S.append(f"- [{h['repo']}] {h['type']} {h['id']}: {(h.get('msg') or h.get('title'))[:110]}")
S.append("")
S.append("### Next-sweep watermark")
for key, w in watermark["repos"].items():
    S.append(f"- {w['repo']}: main `{w['latest_main_sha'][:10]}`, merged #{w['latest_merged_pr']}, open #{w['latest_open_pr']}, total open {w['total_open_prs']} @ {w['timestamp']}")
open(os.path.join(W_DIR, "LATEST_DELTA_SUMMARY.md"), "w").write("\n".join(S) + "\n")

print(json.dumps({"base": BASE, "now": NOW,
                  "counts": {k: {"commits": len(v["commits"]), "merged": v["merged_total"],
                                 "open_updated": len(v["open_updated"]), "total_open": v["total_open"]}
                            for k, v in report["repos"].items()},
                  "alerts": len(alerts), "high_signal": len(high_signal)}, indent=1))
