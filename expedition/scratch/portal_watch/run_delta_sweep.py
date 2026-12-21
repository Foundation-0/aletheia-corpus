#!/usr/bin/env python3
"""LPI-140 delta sweep: formal-conjectures + atlas-lean. Batches all gh api calls."""
import json, subprocess, sys, re, datetime, os

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = os.path.join(OUT, "fc_atlas_watermark.json")

with open(WM_PATH) as f:
    wm = json.load(f)
BASELINE = wm["generated"]  # last sweep timestamp
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
KEYWORDS = ["bell","54767","touchard","fuss","catalan","supercongru","600-cell","h_4","h4",
    "spherical design","kissing","leech","e8","e_8","lattice","banaszczyk","gaussian",
    "schur","resistance","strassen","tensor rank","matrix multiplication","kerr","penrose",
    "hawking","krawtchouk","delsarte","trifference","cerny","černý","fejer","riesz",
    "farey","stern","brocot","dedekind","continued fraction","ramsey","hypergraph",
    "kneser","efface","conjecture"]

REPOS = {
    "fc": {"full": "google-deepmind/formal-conjectures", "open_max": 100},
    "atlas": {"full": "facebookresearch/atlas-lean", "open_max": 200},
}

def gh(*args):
    p = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if p.returncode != 0:
        return {"__error__": p.stderr.strip()[:300]}
    try:
        return json.loads(p.stdout)
    except Exception:
        return {"__raw__": p.stdout[:500]}

def gh_all(paginated_args, max_items):
    out, page = [], 1
    while len(out) < max_items:
        sep = "&" if "?" in paginated_args[0] else "?"
        res = gh(paginated_args[0] + f"{sep}page={page}&per_page=100")
        if isinstance(res, dict):
            res = res.get("items", [])
        if not res:
            break
        out.extend(res)
        if len(res) < 100:
            break
        page += 1
    return out[:max_items]

def text_of(it):
    return " ".join(str(it.get(k) or "") for k in ("title","body","message","commit"))

def flags(text):
    t = text.lower()
    hits = [k for k in KEYWORDS if k in t]
    nums = {int(m) for m in re.findall(r"#(\d+)", text)} & TARGETS
    # also bare issue refs like " closes 151"
    nums |= {int(m) for m in re.findall(r"\b(151|195|243|273|311|361|600|616|628|642|644|686|1056|1082)\b", text)}
    return hits, sorted(nums)

data = {"baseline": BASELINE, "generated": now, "repos": {}}
alerts = []

for key, cfg in REPOS.items():
    full = cfg["full"]
    r = {"repo": full}
    # 1. latest main sha
    c = gh(f"repos/{full}/commits?per_page=1")
    r["latest_main_sha"] = c[0]["sha"] if isinstance(c, list) and c else None
    # 2. commits since baseline
    commits = gh_all([f"repos/{full}/commits?since={BASELINE}"], 40)
    r["commits"] = [{
        "sha": x["sha"][:12], "author": (x["commit"]["author"] or {}).get("name"),
        "date": x["commit"]["author"]["date"],
        "message": x["commit"]["message"].split("\n")[0][:200],
    } for x in commits]
    # 3. merged PRs updated since baseline
    merged = gh_all([f"search/issues?q=repo:{full}+is:pr+is:merged+updated:>={BASELINE}&sort=updated&order=desc"], 40)
    r["merged_prs"] = [{
        "number": x["number"], "title": x["title"][:160],
        "author": (x.get("user") or {}).get("login"),
        "updated_at": x["updated_at"],
        "labels": [l["name"] for l in x.get("labels", [])][:6],
    } for x in merged]
    # 4. open PRs
    open_prs = gh_all([f"search/issues?q=repo:{full}+is:pr+is:open&sort=updated&order=desc"], cfg["open_max"])
    total = gh(f"search/issues?q=repo:{full}+is:pr+is:open&per_page=1")
    r["total_open_prs"] = total.get("total_count") if isinstance(total, dict) else None
    r["open_prs"] = [{
        "number": x["number"], "title": x["title"][:160],
        "author": (x.get("user") or {}).get("login"),
        "created_at": x["created_at"], "updated_at": x["updated_at"],
        "new": x["created_at"] >= BASELINE,
        "labels": [l["name"] for l in x.get("labels", [])][:6],
    } for x in open_prs]
    # high-signal scan
    scan = []
    for kind, items in (("commit", r["commits"]), ("merged", r["merged_prs"]), ("open", r["open_prs"])):
        for it in items:
            hits, nums = flags(text_of(it))
            if hits or nums:
                scan.append({"kind": kind, "ref": it.get("sha") or it["number"],
                             "title": it.get("message") or it["title"], "keywords": hits, "targets": nums})
                if nums:
                    alerts.append({"repo": key, "kind": kind, **scan[-1]})
    r["high_signal"] = scan
    data["repos"][key] = r

# new watermark
newwm = {"baseline": BASELINE, "generated": now,
         "previous_generated": wm.get("generated"), "repos": {}}
for key, cfg in REPOS.items():
    r = data["repos"][key]
    newwm["repos"][key] = {
        "repo": cfg["full"], "latest_main_sha": r["latest_main_sha"],
        "latest_merged_pr": max([p["number"] for p in r["merged_prs"]] or [wm["repos"][key]["latest_merged_pr"]]),
        "latest_open_pr": max([p["number"] for p in r["open_prs"]] or [wm["repos"][key]["latest_open_pr"]]),
        "total_open_prs": r["total_open_prs"], "timestamp": now}

with open(WM_PATH, "w") as f:
    json.dump(newwm, f, indent=2)
with open(os.path.join(OUT, "delta_raw.json"), "w") as f:
    json.dump({"watermark": newwm, "data": data, "alerts": alerts}, f, indent=2)

print(json.dumps({"baseline": BASELINE, "generated": now,
    "counts": {k: {"commits": len(v["commits"]), "merged": len(v["merged_prs"]),
                   "open_fetched": len(v["open_prs"]), "total_open": v["total_open_prs"],
                   "new_open": sum(1 for p in v["open_prs"] if p["new"])}
               for k, v in data["repos"].items()},
    "alerts": alerts}, indent=2))
