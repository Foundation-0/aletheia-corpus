import json, subprocess, sys, re
from datetime import datetime, timezone

DIR = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch"
WM_PATH = DIR + "/fc_atlas_watermark.json"
try:
    wm = json.load(open(WM_PATH))
    baseline = wm.get("baseline") or "2026-12-18T14:00:00Z"
except Exception:
    baseline = "2026-12-18T14:00:00Z"
now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
FC, AT = "google-deepmind/formal-conjectures", "facebookresearch/atlas-lean"

def gh(*args):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True, timeout=120)
    if r.returncode != 0:
        return {"__error__": r.stderr.strip()[:300]}
    return json.loads(r.stdout)

def gh_all(*args):
    out = []
    page = 1
    while True:
        d = gh(*args, "-f", f"page={page}", "-f", "per_page=100")
        if isinstance(d, dict) or not d:
            break
        out.extend(d)
        if len(d) < 100:
            break
        page += 1
        if page > 4:
            break
    return out

repos = {"fc": FC, "atlas": AT}
data = {"baseline": baseline, "now": now, "repos": {}}

for key, repo in repos.items():
    rd = {}
    # 1. commits on main since baseline
    commits = gh_all("-X", "GET", f"/repos/{repo}/commits", "-f", f"since={baseline}", "-f", "sha=main")
    clist = []
    for c in commits[:40]:
        files = []
        det = gh("-X", "GET", f"/repos/{repo}/commits/{c['sha']}")
        if isinstance(det, dict) and "files" in det:
            files = [f["filename"] for f in det["files"]]
        clist.append({
            "sha": c["sha"][:12], "author": (c["commit"]["author"] or {}).get("name"),
            "date": c["commit"]["author"]["date"],
            "message": c["commit"]["message"].split("\n")[0][:200],
            "files": files[:15],
        })
    rd["commits"] = clist
    rd["latest_main_sha"] = commits[0]["sha"][:12] if commits else None
    # 2. merged PRs since baseline (search API)
    merged = gh("-X", "GET", "/search/issues", "-f", f"q=repo:{repo} is:pr is:merged merged:>={baseline}",
                "-f", "sort=updated", "-f", "order=desc", "-f", "per_page=40")
    mlist = []
    if isinstance(merged, dict) and "items" in merged:
        rd["merged_total"] = merged.get("total_count")
        for it in merged["items"][:40]:
            mlist.append({"pr": it["number"], "title": it["title"][:150],
                          "author": (it.get("user") or {}).get("login"),
                          "updated": it["updated_at"]})
    else:
        rd["merged_total"] = 0
    rd["merged"] = mlist
    # 3. open PRs
    limit = 100 if key == "fc" else 200
    openprs = gh_all("-X", "GET", f"/repos/{repo}/pulls", "-f", "state=open",
                     "-f", "sort=updated", "-f", "direction=desc")[:limit]
    olist = [{"pr": p["number"], "title": p["title"][:150],
              "author": (p.get("user") or {}).get("login"),
              "created": p["created_at"], "updated": p["updated_at"]} for p in openprs]
    rd["open"] = olist
    rd["total_open_prs"] = len(openprs) if len(openprs) < limit else None
    # total open count via search
    tot = gh("-X", "GET", "/search/issues", "-f", f"q=repo:{repo} is:pr is:open", "-f", "per_page=1")
    rd["total_open_prs"] = tot.get("total_count") if isinstance(tot, dict) else None
    if olist:
        rd["latest_open_pr"] = max(p["pr"] for p in olist)
    data["repos"][key] = rd

json.dump(data, open(DIR + "/delta_raw.json", "w"), indent=1)

# ---- Scanner ----
TARGETS = {151,195,243,273,311,361,600,616,628,642,644,686,1056,1082}
PILLARS = ["bell","54767","touchard","fuss","catalan","supercongruence","600-cell","600 cell","h_4","h4",
           "spherical design","kissing","leech","e8","lattice","banaszczyk","gaussian","schur","resistance",
           "strassen","matrix multiplication","tensor rank","kerr","penrose","hawking","krawtchouk","delsarte",
           "trifference","cerny","černý","fejer","fejér","riesz","farey","stern-brocot","stern–brocot",
           "dedekind","continued fraction","ramsey","hypergraph","transversal","kneser","erdős","erdos"]
collisions, pillar_hits = [], []

def scan(kind, repo, num, text):
    t = (text or "").lower()
    nums = set(int(m) for m in re.findall(r"#(\d{1,5})", text or ""))
    for m in re.findall(r"\b(\d{1,5})\b", text or ""):
        nums.add(int(m))
    hit = nums & TARGETS
    if hit:
        collisions.append({"kind": kind, "repo": repo, "ref": num, "targets": sorted(hit), "text": (text or "")[:200]})
    ph = [p for p in PILLARS if p in t]
    if ph:
        pillar_hits.append({"kind": kind, "repo": repo, "ref": num, "pillars": ph, "text": (text or "")[:200]})

for key, repo in repos.items():
    rd = data["repos"][key]
    for c in rd["commits"]:
        scan("commit", key, c["sha"], c["message"] + " " + " ".join(c["files"]))
    for m in rd["merged"]:
        scan("merged_pr", key, m["pr"], m["title"])
    for o in rd["open"]:
        scan("open_pr", key, o["pr"], o["title"])

data["collisions"] = collisions
data["pillar_hits"] = pillar_hits
json.dump(data, open(DIR + "/delta_raw.json", "w"), indent=1)

# ---- watermark update ----
wm["baseline"] = now
wm["generated"] = now
for key, repo in repos.items():
    rd = data["repos"][key]
    wm["repos"][key] = {
        "repo": repo,
        "latest_main_sha": rd.get("latest_main_sha"),
        "latest_merged_pr": max([m["pr"] for m in rd["merged"]]) if rd["merged"] else wm["repos"][key].get("latest_merged_pr"),
        "latest_open_pr": rd.get("latest_open_pr") or wm["repos"][key].get("latest_open_pr"),
        "total_open_prs": rd.get("total_open_prs"),
        "timestamp": now,
    }
json.dump(wm, open(WM_PATH, "w"), indent=2)

# ---- counts ----
for key in repos:
    rd = data["repos"][key]
    print(f"{key}: commits={len(rd['commits'])} merged={len(rd['merged'])} (total {rd.get('merged_total')}) open_fetched={len(rd['open'])} total_open={rd.get('total_open_prs')}")
print("collisions:", len(collisions))
for c in collisions:
    print("  COLLISION:", c)
print("pillar_hits:", len(pillar_hits))
