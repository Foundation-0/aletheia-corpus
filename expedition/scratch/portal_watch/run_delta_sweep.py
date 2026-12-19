import json, subprocess, os, re, sys
from datetime import datetime, timezone
from concurrent.futures import ThreadPoolExecutor

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = os.path.join(BASE, "fc_atlas_watermark.json")

ERDOS = [151, 195, 243, 273, 311, 361, 600, 616, 628, 642, 644, 686, 1056, 1082]
PILLARS = ["bell", "54767", "touchard", "fuss", "catalan", "supercongruence",
    "600-cell", "600 cell", "h_4", "spherical design", "kissing", "leech",
    "e8", "e_8", "lattice", "banaszczyk", "gaussian", "schur", "resistance",
    "strassen", "matrix multiplication", "tensor rank", "kerr", "penrose",
    "hawking", "krawtchouk", "delsarte", "trifference", "cerny", "černý",
    "fejer", "fejér", "riesz", "farey", "stern-brocot", "stern brocot",
    "dedekind", "continued fraction", "ramsey", "hypergraph", "kneser",
    "erdős", "erdos"]

REPOS = {
    "fc": {"repo": "google-deepmind/formal-conjectures", "open_per_page": 100, "pages": 1},
    "atlas": {"repo": "facebookresearch/atlas-lean", "open_per_page": 100, "pages": 2},
}

def gh(url):
    r = subprocess.run(["gh", "api", url], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {url}: {r.stderr.strip()}")
    return json.loads(r.stdout) if r.stdout.strip() else None

def load_watermark():
    if os.path.exists(WM_PATH):
        with open(WM_PATH) as f:
            return json.load(f)
    return None

def scan_text(text):
    t = (text or "").lower()
    hits = [p for p in PILLARS if p in t]
    collisions = [n for n in ERDOS if re.search(rf"#{n}\b", text or "")]
    return hits, collisions

def process_repo(key, cfg, since):
    repo = cfg["repo"]
    out = {"repo": repo, "since": since}
    # 1. Commits on main since baseline
    commits = gh(f"repos/{repo}/commits?sha=main&since={since}&per_page=40") or []
    def detail(c):
        try:
            d = gh(f"repos/{repo}/commits/{c['sha']}")
            files = [f["filename"] for f in d.get("files", [])]
        except Exception:
            files = []
        return {**c, "files": files}
    with ThreadPoolExecutor(max_workers=16) as ex:
        commits = list(ex.map(detail, commits))
    out["commits"] = [{
        "sha": c["sha"][:12], "date": c["commit"]["author"]["date"],
        "author": c["commit"]["author"]["name"],
        "message": c["commit"]["message"].split("\n")[0],
        "files": c["files"][:15],
    } for c in commits]
    # 2. Merged PRs since baseline (search API)
    merged = gh(f"search/issues?q=repo:{repo}+type:pr+is:merged+merged:>={since}&sort=updated&order=desc&per_page=40") or {}
    out["merged_prs"] = [{
        "number": it["number"], "title": it["title"], "author": it["user"]["login"],
        "merged_at": (it.get("pull_request") or {}).get("merged_at"),
        "updated_at": it["updated_at"],
        "labels": [l["name"] for l in it.get("labels", [])],
    } for it in merged.get("items", [])]
    out["merged_total"] = merged.get("total_count", 0)
    # 3. Open PRs updated since baseline (paginated)
    open_prs = []
    for page in range(1, cfg["pages"] + 1):
        batch = gh(f"repos/{repo}/pulls?state=open&sort=updated&direction=desc&per_page={cfg['open_per_page']}&page={page}") or []
        open_prs.extend(batch)
        if len(batch) < cfg["open_per_page"]:
            break
    out["open_prs"] = [{
        "number": p["number"], "title": p["title"], "author": p["user"]["login"],
        "created_at": p["created_at"], "updated_at": p["updated_at"],
        "labels": [l["name"] for l in p.get("labels", [])],
    } for p in open_prs if p["updated_at"] >= since]
    # total open count + newly opened count
    total = gh(f"search/issues?q=repo:{repo}+type:pr+state:open&per_page=1") or {}
    new_open = gh(f"search/issues?q=repo:{repo}+type:pr+state:open+created:>={since}&per_page=100&sort=created&order=desc") or {}
    out["total_open_prs"] = total.get("total_count", 0)
    out["newly_opened"] = [{
        "number": it["number"], "title": it["title"], "author": it["user"]["login"],
        "created_at": it["created_at"],
    } for it in new_open.get("items", [])]
    out["newly_opened_total"] = new_open.get("total_count", 0)
    # latest main sha / PR numbers for watermark
    out["latest_main_sha"] = commits[0]["sha"] if commits else None
    all_nums = [p["number"] for p in out["open_prs"]] + [p["number"] for p in out["newly_opened"]]
    out["latest_open_pr"] = max(all_nums) if all_nums else None
    merged_nums = [p["number"] for p in out["merged_prs"]]
    out["latest_merged_pr"] = max(merged_nums) if merged_nums else None
    return out

def main():
    wm = load_watermark()
    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    if wm:
        baselines = {k: v.get("timestamp") for k, v in wm["repos"].items()}
        prev_open = {k: v.get("total_open_prs") for k, v in wm["repos"].items()}
    else:
        baselines = {k: "2026-12-18T14:00:00Z" for k in REPOS}
        prev_open = {}
    results = {}
    for key, cfg in REPOS.items():
        results[key] = process_repo(key, cfg, baselines.get(key) or "2026-12-18T14:00:00Z")
        print(f"[{key}] done: {len(results[key]['commits'])} commits, "
              f"{len(results[key]['merged_prs'])} merged, {len(results[key]['open_prs'])} open-updated, "
              f"{results[key]['newly_opened_total']} newly opened", file=sys.stderr)

    # High-signal scan
    collisions, high_signal = [], []
    for key, res in results.items():
        for c in res["commits"]:
            text = c["message"] + " " + " ".join(c["files"])
            hits, coll = scan_text(text)
            if coll:
                collisions.append({"repo": key, "type": "commit", "id": c["sha"], "erdos": coll, "title": c["message"]})
            if hits:
                high_signal.append({"repo": key, "type": "commit", "id": c["sha"], "date": c["date"], "title": c["message"], "hits": hits})
        for p in res["merged_prs"]:
            text = p["title"] + " " + " ".join(p["labels"])
            hits, coll = scan_text(text)
            if coll:
                collisions.append({"repo": key, "type": "merged_pr", "id": p["number"], "erdos": coll, "title": p["title"]})
            if hits:
                high_signal.append({"repo": key, "type": "merged_pr", "id": p["number"], "date": p["merged_at"], "title": p["title"], "hits": hits})
        for p in res["open_prs"] + res["newly_opened"]:
            text = p["title"]
            hits, coll = scan_text(text)
            if coll:
                collisions.append({"repo": key, "type": "open_pr", "id": p["number"], "erdos": coll, "title": p["title"]})
            if hits:
                high_signal.append({"repo": key, "type": "open_pr", "id": p["number"], "date": p.get("updated_at") or p.get("created_at"), "title": p["title"], "hits": hits})

    # New watermark
    new_wm = {"baseline": wm["baseline"] if wm else "2026-12-18T14:00:00Z", "generated": now, "repos": {}}
    old_repos = (wm or {}).get("repos", {})
    for key, res in results.items():
        old = old_repos.get(key, {})
        new_wm["repos"][key] = {
            "repo": res["repo"],
            "latest_main_sha": res["latest_main_sha"] or old.get("latest_main_sha"),
            "latest_merged_pr": res["latest_merged_pr"] or old.get("latest_merged_pr"),
            "latest_open_pr": res["latest_open_pr"] or old.get("latest_open_pr"),
            "total_open_prs": res["total_open_prs"], "timestamp": now,
        }
    with open(WM_PATH, "w") as f:
        json.dump(new_wm, f, indent=2)

    # Reports
    lines = [f"# Delta Report — {now}", ""]
    summary = {"now": now, "collisions": collisions, "repos": {}}
    for key, res in results.items():
        prev = prev_open.get(key)
        velocity = (res["total_open_prs"] - prev) if prev is not None else None
        summary["repos"][key] = {
            "new_commits": len(res["commits"]), "new_merged_prs": len(res["merged_prs"]),
            "open_updated": len(res["open_prs"]), "newly_opened": res["newly_opened_total"],
            "total_open": res["total_open_prs"], "open_velocity_delta": velocity,
            "latest_main_sha": res["latest_main_sha"],
        }
        lines += [f"## {res['repo']}", "",
            f"- New commits on main: {len(res['commits'])}",
            f"- Newly merged PRs: {len(res['merged_prs'])} (total merged since baseline: {res['merged_total']})",
            f"- Open PRs updated since baseline: {len(res['open_prs'])}",
            f"- Newly opened PRs: {res['newly_opened_total']}",
            f"- Total open PRs: {res['total_open_prs']} (delta vs previous: {velocity if velocity is not None else 'n/a'})", ""]
        if res["commits"]:
            lines += ["### New commits", ""]
            for c in res["commits"]:
                lines.append(f"- `{c['sha']}` {c['date']} {c['author']}: {c['message']}")
            lines.append("")
        if res["merged_prs"]:
            lines += ["### Newly merged PRs", ""]
            for p in res["merged_prs"]:
                lines.append(f"- #{p['number']} {p['title']} (@{p['author']}, merged {p['merged_at']})")
            lines.append("")
        if res["newly_opened"]:
            lines += ["### Newly opened PRs", ""]
            for p in res["newly_opened"]:
                lines.append(f"- #{p['number']} {p['title']} (@{p['author']}, {p['created_at']})")
            lines.append("")
    lines += ["## Collision Alerts (Erdős targets)", ""]
    lines += [f"- {c['repo']} {c['type']} {c['id']}: touches #{c['erdos']} — {c['title']}" for c in collisions] or ["- None"]
    lines += ["", "## High-Signal Items (pillar keywords)", ""]
    high_signal.sort(key=lambda h: (h["date"] or ""), reverse=True)
    lines += [f"- [{h['repo']}] {h['type']} {h['id']}: {h['title']} (hits: {', '.join(h['hits'][:5])})" for h in high_signal[:60]] or ["- None"]
    with open(os.path.join(BASE, "LATEST_DELTA_REPORT.md"), "w") as f:
        f.write("\n".join(lines))

    # Executive summary
    s = [f"# Delta Summary — {now}", ""]
    for key, r in summary["repos"].items():
        s.append(f"**{new_wm['repos'][key]['repo']}**")
        s.append(f"- New commits: {r['new_commits']} | Newly merged PRs: {r['new_merged_prs']} | Newly opened PRs: {r['newly_opened']} | Open PRs updated: {r['open_updated']}")
        s.append(f"- Total open PRs: {r['total_open']} (velocity delta: {r['open_velocity_delta'] if r['open_velocity_delta'] is not None else 'n/a'} vs earlier baseline)")
        s.append(f"- Latest main SHA: {r['latest_main_sha']}")
        s.append("")
    s.append(f"## Collision Alerts: {len(collisions)}")
    for c in collisions:
        s.append(f"- ALERT [{c['repo']}] {c['type']} {c['id']}: Erdős targets {c['erdos']} — {c['title']}")
    if not collisions:
        s.append("- None")
    s.append("")
    s.append("## Top High-Signal Items (top 10)")
    for h in high_signal[:10]:
        s.append(f"- [{h['repo']}] {h['type']} {h['id']} ({h['date']}): {h['title']}")
    if not high_signal:
        s.append("- None")
    s.append("")
    s.append("## Next-sweep watermark")
    s.append("```json")
    s.append(json.dumps(new_wm["repos"], indent=2))
    s.append("```")
    with open(os.path.join(BASE, "LATEST_DELTA_SUMMARY.md"), "w") as f:
        f.write("\n".join(s))
    print(json.dumps({"collisions": len(collisions), "high_signal": len(high_signal), "summary": summary["repos"]}, indent=2))

main()
