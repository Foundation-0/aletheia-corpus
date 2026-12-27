#!/usr/bin/env python3
import base64
import json
import pathlib
import re
import subprocess
import sys
import urllib.parse
from concurrent.futures import ThreadPoolExecutor, as_completed

OUT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_polloxddd")
RAW = OUT / "raw"
README_DIR = RAW / "readmes"
README_DIR.mkdir(parents=True, exist_ok=True)


def gh_json(path: str):
    p = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    if p.returncode != 0:
        return None, p.stderr.strip()[:200]
    try:
        return json.loads(p.stdout), None
    except Exception as e:
        return None, str(e)


def harvest_repo(repo: dict):
    name = repo["name"]
    owner = "PolloXDDD"
    default_br = repo.get("default_branch") or "main"
    rec = {
        "name": name,
        "full_name": f"{owner}/{name}",
        "url": repo.get("html_url"),
        "private": repo.get("private"),
        "fork": repo.get("fork"),
        "archived": repo.get("archived"),
        "language": repo.get("language"),
        "stars": repo.get("stargazers_count", 0),
        "forks": repo.get("forks_count", 0),
        "open_issues_count": repo.get("open_issues_count", 0),
        "size_kb": repo.get("size", 0),
        "default_branch": default_br,
        "pushed_at": repo.get("pushed_at"),
        "updated_at": repo.get("updated_at"),
        "description": repo.get("description"),
        "homepage": repo.get("homepage"),
        "topics": repo.get("topics") or [],
        "license": (repo.get("license") or {}).get("spdx_id") if repo.get("license") else None,
        "branches": [],
        "non_default_branches": [],
        "open_prs": [],
        "has_contributing": False,
        "readme_len": 0,
        "top_entries": [],
        "outbound_urls": [],
    }
    branches, _ = gh_json(f"repos/{owner}/{name}/branches?per_page=100")
    if isinstance(branches, list):
        rec["branches"] = [b.get("name") for b in branches]
        non_def = [b.get("name") for b in branches if b.get("name") != default_br]
        for br in non_def[:10]:
            br_enc = urllib.parse.quote(br, safe="")
            def_enc = urllib.parse.quote(default_br, safe="")
            cmp_data, _ = gh_json(f"repos/{owner}/{name}/compare/{def_enc}...{br_enc}")
            if isinstance(cmp_data, dict):
                rec["non_default_branches"].append({
                    "name": br,
                    "ahead_by": cmp_data.get("ahead_by"),
                    "behind_by": cmp_data.get("behind_by"),
                    "status": cmp_data.get("status"),
                })
            else:
                rec["non_default_branches"].append({"name": br, "status": "compare_failed"})

    prs, _ = gh_json(f"repos/{owner}/{name}/pulls?state=open&per_page=100")
    if isinstance(prs, list):
        for pr in prs[:20]:
            rec["open_prs"].append({
                "number": pr.get("number"),
                "title": pr.get("title"),
                "head": (pr.get("head") or {}).get("ref"),
                "base": (pr.get("base") or {}).get("ref"),
                "user": (pr.get("user") or {}).get("login"),
                "url": pr.get("html_url"),
            })

    contents, _ = gh_json(f"repos/{owner}/{name}/contents")
    if isinstance(contents, list):
        names = [c.get("name", "") for c in contents]
        rec["top_entries"] = names[:40]
        rec["has_contributing"] = any(n.lower().startswith("contributing") for n in names)

    rm, _ = gh_json(f"repos/{owner}/{name}/readme")
    if isinstance(rm, dict) and rm.get("content"):
        try:
            text = base64.b64decode(rm["content"]).decode("utf-8", errors="replace")
            (README_DIR / f"{name}.md").write_text(text)
            rec["readme_len"] = len(text)
            urls = sorted(set(re.findall(r"https?://[^\s\)\]>\"'`]+", text)))
            rec["outbound_urls"] = urls[:100]
        except Exception:
            pass
    return rec


def main():
    repos = json.loads((RAW / "repos.json").read_text())
    pub = [r for r in repos if not r.get("private")]
    print(f"Harvesting {len(pub)} public PolloXDDD repos...")
    recs = []
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(harvest_repo, r): r["name"] for r in pub}
        for f in as_completed(futs):
            n = futs[f]
            try:
                recs.append(f.result())
            except Exception as e:
                print(f"ERR {n}: {e}", file=sys.stderr)
    recs.sort(key=lambda x: (bool(x["fork"]), -x["stars"], x["name"].lower()))
    (RAW / "harvest_all.json").write_text(json.dumps(recs, indent=2))
    orig = [r for r in recs if not r["fork"]]
    br_hits = [r for r in recs if r["non_default_branches"]]
    pr_hits = [r for r in recs if r["open_prs"]]
    no_lic = [r for r in orig if not r["license"]]
    print(f"DONE: pub={len(recs)} orig={len(orig)} fork={len(recs)-len(orig)} nondef_br_repos={len(br_hits)} open_pr_repos={len(pr_hits)} orig_no_lic={len(no_lic)}")
    for r in br_hits:
        bstr = ", ".join(f"{b['name']}(+{b.get('ahead_by')}/-{b.get('behind_by')})" for b in r["non_default_branches"][:6])
        print(f"  BR [{ 'F' if r['fork'] else 'O' }] {r['name']}: {bstr}")
    for r in pr_hits:
        pstr = ", ".join(f"#{p['number']}:{p['title'][:45]}" for p in r["open_prs"][:5])
        print(f"  PR [{ 'F' if r['fork'] else 'O' }] {r['name']}: {pstr}")
    # Also report repos with no README but non-empty top_entries
    print("=== Top non-empty entries (selected/recent) ===")
    for r in recs:
        if not r["fork"] and (r["readme_len"] == 0 or r["pushed_at"][:7] >= "2026-12" or "OMEGA" in r["name"].upper()):
            print(f"  {r['name'][:36]:<36} ({r['pushed_at'][:10]}) rm={r['readme_len']:<6} lic={str(r['license'] or 'NONE'):<10} files={len(r['top_entries'])}:{','.join(r['top_entries'][:6])}")


if __name__ == "__main__":
    main()
