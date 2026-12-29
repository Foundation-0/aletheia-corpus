#!/usr/bin/env python3
"""SOP-9/10/18 full author-graph excavation for github.com/enuminous."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed

OUT = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw"
os.makedirs(OUT, exist_ok=True)
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")

def api(path, paginate=False, retries=3):
    cmd = ["gh", "api"]
    if paginate:
        cmd.append("--paginate")
    cmd.append(path)
    for attempt in range(retries):
        p = subprocess.run(cmd, capture_output=True, text=True, env=ENV)
        if p.returncode == 0:
            raw = p.stdout.strip()
            if not raw:
                return []
            if paginate:
                # gh --paginate outputs concatenated JSON arrays
                dec = json.JSONDecoder()
                out, idx = [], 0
                while idx < len(raw):
                    while idx < len(raw) and raw[idx] in ' \n\r\t':
                        idx += 1
                    if idx >= len(raw):
                        break
                    obj, idx = dec.raw_decode(raw, idx)
                    if isinstance(obj, list):
                        out.extend(obj)
                    else:
                        out.append(obj)
                return out
            try:
                return json.loads(raw)
            except json.JSONDecodeError:
                dec = json.JSONDecoder()
                return dec.raw_decode(raw)[0]
        time.sleep(1 + attempt * 2)
    return {"_error": p.stderr.strip()[:400], "_path": path}

def save(name, obj):
    with open(os.path.join(OUT, name), "w") as f:
        json.dump(obj, f, indent=1)

print("user, orgs, gists...", flush=True)
user = api("users/enuminous")
save("user.json", user)
save("orgs.json", api("users/enuminous/orgs"))
save("gists.json", api("users/enuminous/gists?per_page=100"))
repos = api("users/enuminous/repos?per_page=100&type=owner", paginate=True)
repos = [r for r in repos if isinstance(r, dict) and r.get("private") is False and r.get("isPrivate") is not True]
print("public owner repos:", len(repos), flush=True)
save("repos.json", repos)

def inspect(repo):
    name = repo["name"]
    full = repo["full_name"]
    d = {
        "name": name, "full_name": full, "description": repo.get("description"),
        "license": (repo.get("license") or {}).get("spdx_id") if isinstance(repo.get("license"), dict) else None,
        "license_raw": repo.get("license"),
        "default_branch": repo.get("default_branch"),
        "language": repo.get("language"), "pushed_at": repo.get("pushed_at"),
        "created_at": repo.get("created_at"), "updated_at": repo.get("updated_at"),
        "stargazers_count": repo.get("stargazers_count"),
        "forks_count": repo.get("forks_count"),
        "fork": repo.get("fork"), "archived": repo.get("archived"),
        "homepage": repo.get("homepage"), "topics": repo.get("topics"),
        "size": repo.get("size"), "html_url": repo.get("html_url"),
        "isPrivate": repo.get("isPrivate"),
    }
    br = api(f"repos/{full}/branches?per_page=100", paginate=True)
    d["branches"] = [b.get("name") for b in br if isinstance(b, dict)]
    d["non_default_branches"] = [b for b in d["branches"] if b != repo.get("default_branch")]
    prs = api(f"repos/{full}/pulls?state=open&per_page=100", paginate=True)
    d["open_prs"] = [{"number": p.get("number"), "title": p.get("title"), "head": (p.get("head") or {}).get("ref"), "base": (p.get("base") or {}).get("ref"), "created_at": p.get("created_at"), "updated_at": p.get("updated_at"), "url": p.get("html_url")} for p in prs if isinstance(p, dict)]
    issues = api(f"repos/{full}/issues?state=open&per_page=100", paginate=True)
    d["open_issues"] = [{"number": i.get("number"), "title": i.get("title"), "created_at": i.get("created_at"), "url": i.get("html_url")} for i in issues if isinstance(i, dict) and "pull_request" not in i]
    # top-level directory tree via git tree on default branch
    sha = repo.get("default_branch") or "HEAD"
    tree = api(f"repos/{full}/git/trees/{sha}")
    if isinstance(tree, dict) and isinstance(tree.get("tree"), list):
        d["top_level_tree"] = [{"path": t.get("path"), "type": t.get("type"), "size": t.get("size")} for t in tree["tree"]]
    else:
        d["top_level_tree_error"] = tree
    save(f"repo_{name}.json", d)
    return name

done = 0
with ThreadPoolExecutor(max_workers=12) as ex:
    futs = {ex.submit(inspect, r): r["name"] for r in repos}
    for f in as_completed(futs):
        try:
            f.result()
        except Exception as e:
            print("ERR", futs[f], e, flush=True)
        done += 1
        if done % 25 == 0:
            print("inspected", done, "/", len(repos), flush=True)
print("DONE", done, flush=True)
