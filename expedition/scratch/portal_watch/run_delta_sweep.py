#!/usr/bin/env python3
"""LPI-140 live delta sweep: formal-conjectures + atlas-lean. Batched gh api helper."""
import json, subprocess, re, os, sys
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

BASE = os.path.dirname(os.path.abspath(__file__))
WM_PATH = os.path.join(BASE, "fc_atlas_watermark.json")

with open(WM_PATH) as f:
    wm = json.load(f)
since = wm.get("generated") or wm.get("baseline") or "2026-12-18T14:00:00Z"
now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

FC = "google-deepmind/formal-conjectures"
AT = "facebookresearch/atlas-lean"
REPOS = {"fc": FC, "atlas": AT}
OPEN_PAGES = {"fc": 1, "atlas": 2}  # 100 / 200 open PRs

def gh(endpoint):
    for _ in range(2):
        try:
            r = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True, timeout=60)
            if r.returncode == 0:
                return json.loads(r.stdout)
        except Exception:
            pass
    return None

def gh_pages(endpoint, max_pages=1):
    out = []
    for p in range(1, max_pages + 1):
        sep = "&" if "?" in endpoint else "?"
        data = gh(f"{endpoint}{sep}page={p}&per_page=100")
        if not data:
            break
        out.extend(data)
        if len(data) < 100:
            break
    return out

def add_files(repo, items, kind):
    def work(it):
        if kind == "commit":
            d = gh(f"repos/{repo}/commits/{it['sha']}")
            it["files"] = [f["filename"] for f in (d or {}).get("files", [])]
        else:
            d = gh(f"repos/{repo}/pulls/{it['number']}/files")
            it["files"] = [f["filename"] for f in (d or [])][:30]
        return it
    with ThreadPoolExecutor(8) as ex:
        return list(ex.map(work, items))

def collect(key):
    repo = REPOS[key]
    out = {"repo": repo}
    # commits on main since baseline
    commits = (gh_pages(f"repos/{repo}/commits?sha=main&since={since}") or [])[:40]
    out["commits"] = add_files(repo, commits, "commit") if commits else []
    # recently merged PRs
    closed = gh_pages(f"repos/{repo}/pulls?state=closed&sort=updated&direction=desc", max_pages=3) or []
    merged = [p for p in closed if p.get("merged_at") and p["merged_at"] >= since][:40]
    out["merged_prs"] = add_files(repo, merged, "pr") if merged else []
    # open PRs
    open_prs = gh_pages(f"repos/{repo}/pulls?state=open&sort=updated&direction=desc", max_pages=OPEN_PAGES[key]) or []
    out["open_prs_fetched"] = len(open_prs)
    out["open_prs_updated_since"] = [p for p in open_prs if p["updated_at"] >= since]
    cnt = gh(f"search/issues?q=repo:{repo}+is:pr+is:open&per_page=1")
    out["total_open_prs"] = (cnt or {}).get("total_count")
    return key, out

results = {}
with ThreadPoolExecutor(2) as ex:
    for key, out in ex.map(collect, REPOS):
        results[key] = out

# ---------- high-signal scanning ----------
TARGETS = [151, 195, 243, 273, 311, 361, 600, 616, 628, 642, 644, 686, 1056, 1082]
target_re = re.compile(r"#(" + "|".join(map(str, TARGETS)) + r")\b")
PILLARS = {
    "Bell/54767/Touchard": ["bell", "54767", "touchard"],
    "Fuss-Catalan": ["fuss-catalan", "fuss catalan"],
    "supercongruences": ["supercongruence"],
    "600-cell/H4/spherical/kissing": ["600-cell", "600 cell", "h4", "spherical design", "kissing"],
    "Leech/E8/lattice/Banaszczyk/Gaussian": ["leech", "e8", "lattice", "banaszczyk", "gaussian"],
    "Schur/resistance/graphs": ["schur", "effective resistance"],
    "Strassen/matmul/tensor rank": ["strassen", "matrix multiplication", "tensor rank"],
    "Kerr/relativity/Penrose/Hawking": ["kerr", "penrose", "hawking", "relativity"],
    "Krawtchouk/Delsarte/trifference/Cerny": ["krawtchouk", "delsarte", "trifference", "cerny", "černý"],
    "discrete harmonic/Fejer-Riesz": ["discrete harmonic", "fejer", "riesz", "isz"],
    "Farey/Stern-Brocot/Dedekind/CF": ["farey", "stern-brocot", "stern brocot", "dedekind", "continued fraction"],
    "Ramsey/hypergraph/Kneser": ["ramsey", "hypergraph", "transversal", "kneser"],
}

def item_text(it, kind):
    if kind == "commit":
        msg = it["commit"]["message"]
        return msg + " " + " ".join(it.get("files", []))
    labels = " ".join(l["name"] for l in it.get("labels", []))
    return (it.get("title") or "") + " " + labels + " " + " ".join(it.get("files", []))

collisions, pillar_hits = [], []
for key, out in results.items():
    repo = out["repo"]
    for kind, items in (("commit", out["commits"]), ("merged", out["merged_prs"]), ("open", out["open_prs_updated_since"])):
        for it in items:
            text = item_text(it, "commit" if kind == "commit" else "pr")
            low = text.lower()
            ref = it.get("sha", "")[:8] if kind == "commit" else f"#{it['number']}"
            title = (it["commit"]["message"].splitlines()[0] if kind == "commit" else it.get("title", ""))[:120]
            if key == "fc":
                for m in target_re.finditer(text):
                    collisions.append({"repo": repo, "kind": kind, "ref": ref, "target": int(m.group(1)), "title": title})
            for pillar, kws in PILLARS.items():
                if any(k in low for k in kws):
                    pillar_hits.append({"repo": repo, "kind": kind, "ref": ref, "pillar": pillar, "title": title})

# ---------- watermark ----------
new_wm = dict(wm)
new_wm["baseline"] = since
new_wm["generated"] = now
for key, out in results.items():
    prev = wm["repos"][key]
    cur = dict(prev)
    if out["commits"]:
        cur["latest_main_sha"] = out["commits"][0]["sha"]
    if out["merged_prs"]:
        cur["latest_merged_pr"] = max(p["number"] for p in out["merged_prs"])
    all_open = out["open_prs_updated_since"]
    if all_open:
        cur["latest_open_pr"] = max(p["number"] for p in all_open)
    if out["total_open_prs"] is not None:
        cur["total_open_prs"] = out["total_open_prs"]
    cur["timestamp"] = now
    new_wm["repos"][key] = cur
with open(WM_PATH, "w") as f:
    json.dump(new_wm, f, indent=2)

with open(os.path.join(BASE, "delta_raw_latest.json"), "w") as f:
    json.dump({"since": since, "generated": now, "results": results,
               "collisions": collisions, "pillar_hits": pillar_hits}, f, indent=1)

# ---------- reports ----------
def fmt_item(key, kind, it):
    if kind == "commit":
        c = it["commit"]
        return f"- `{it['sha'][:8]}` {c['author']['date']} {c['author']['login'] or c['author']['name']}: {c['message'].splitlines()[0][:100]}"
    return f"- PR #{it['number']} [{kind}] {it.get('title','')[:100]} by {it['user']['login']} (updated {it['updated_at']})"

lines = [f"# Delta Report — {now}", "", f"Baseline (since): `{since}`", ""]
for key in ("fc", "atlas"):
    out = results[key]
    lines += [f"## {out['repo']}", "",
              f"- New commits on main since baseline: **{len(out['commits'])}**",
              f"- Newly merged PRs: **{len(out['merged_prs'])}**",
              f"- Open PRs fetched: {out['open_prs_fetched']} | updated since baseline: **{len(out['open_prs_updated_since'])}**",
              f"- Total open PRs: **{out['total_open_prs']}** (prev watermark: {wm['repos'][key]['total_open_prs']})", ""]
    for kind, items in (("commit", out["commits"]), ("merged", out["merged_prs"]), ("open", out["open_prs_updated_since"][:40])):
        if items:
            lines.append(f"### {kind} ({len(items)})")
            lines += [fmt_item(key, kind, it) for it in items[:40]]
            lines.append("")
lines += ["## Collision Alerts (Erdos targets)", ""]
lines += [f"- {c['repo']} {c['kind']} {c['ref']} touches target #{c['target']}: {c['title']}" for c in collisions] or ["- None"]
lines += ["", "## Pillar Hits", ""]
lines += [f"- [{p['pillar']}] {p['repo']} {p['kind']} {p['ref']}: {p['title']}" for p in pillar_hits] or ["- None"]
with open(os.path.join(BASE, "LATEST_DELTA_REPORT.md"), "w") as f:
    f.write("\n".join(lines))

# summary <=30 lines
atlas_prev = 23447
fc_prev = wm["repos"]["fc"]["total_open_prs"]
n_new_open_fc = len(results["fc"]["open_prs_updated_since"])
n_new_open_at = len(results["fc" if False else "atlas"]["open_prs_updated_since"])
top = pillar_hits[:10] or collisions[:10]
s = [f"# Delta Summary — {now}", "",
     f"Window: since {since}",
     f"formal-conjectures: {len(results['fc']['commits'])} new commits, {len(results['fc']['merged_prs'])} newly merged PRs, {n_new_open_fc} open PRs updated; total open {results['fc']['total_open_prs']} (prev {fc_prev})",
     f"atlas-lean: {len(results['atlas']['commits'])} new commits, {len(results['atlas']['merged_prs'])} newly merged PRs, {n_new_open_at} open PRs updated; total open {results['atlas']['total_open_prs']} (vs 23447 baseline: {results['atlas']['total_open_prs']-atlas_prev:+d}, vs last sweep {wm['repos']['atlas']['total_open_prs']}: {results['atlas']['total_open_prs']-wm['repos']['atlas']['total_open_prs']:+d})",
     f"Collision Alerts: {len(collisions)}",
     ]
s += [f"  - ALERT {c['repo']} {c['kind']} {c['ref']} -> target #{c['target']}: {c['title']}" for c in collisions] or ["  - none"]
s += ["", "Top high-signal items:"]
s += [f"  - [{h['pillar']}] {h['repo']} {h['kind']} {h['ref']}: {h['title']}" for h in top] or ["  - none"]
s += ["", f"Next-sweep watermark: fc main {new_wm['repos']['fc']['latest_main_sha'][:8]}, merged PR {new_wm['repos']['fc']['latest_merged_pr']}, open {new_wm['repos']['fc']['latest_open_pr']}, total {new_wm['repos']['fc']['total_open_prs']} | atlas main {new_wm['repos']['atlas']['latest_main_sha'][:8]}, merged PR {new_wm['repos']['atlas']['latest_merged_pr']}, open {new_wm['repos']['atlas']['latest_open_pr']}, total {new_wm['repos']['atlas']['total_open_prs']} @ {now}"]
with open(os.path.join(BASE, "LATEST_DELTA_SUMMARY.md"), "w") as f:
    f.write("\n".join(s))

print(json.dumps({"since": since, "now": now,
                  "fc": {k: (len(v) if isinstance(v, list) else v) for k, v in results["fc"].items() if k != "repo"},
                  "atlas": {k: (len(v) if isinstance(v, list) else v) for k, v in results["atlas"].items() if k != "repo"},
                  "collisions": len(collisions), "pillar_hits": len(pillar_hits)}, indent=1))
