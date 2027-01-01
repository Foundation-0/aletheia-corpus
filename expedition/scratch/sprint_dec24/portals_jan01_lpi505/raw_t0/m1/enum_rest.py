import json, subprocess, concurrent.futures

all_repos = json.load(open('all_repos.json'))
repos_flat = [r for rs in all_repos.values() for r in rs]

def gh(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        return {"__error__": r.stderr.strip()[:150]}
    try:
        return json.loads(r.stdout)
    except Exception:
        return {"__error__": r.stdout[:150]}

def probe(repo):
    owner, name = repo["owner"]["login"], repo["name"]
    base = f"repos/{owner}/{name}"
    branches = gh(base + "/branches?per_page=100")
    pulls = gh(base + "/pulls?state=open&per_page=100")
    issues = gh(base + "/issues?state=open&per_page=100")
    return {"owner": owner, "name": name,
            "default_branch": repo.get("default_branch"),
            "branches": branches if isinstance(branches, list) else branches,
            "pulls": pulls if isinstance(pulls, list) else pulls,
            "issues": issues if isinstance(issues, list) else issues}

results = []
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
    futs = [ex.submit(probe, r) for r in repos_flat]
    for i, fut in enumerate(concurrent.futures.as_completed(futs)):
        results.append(fut.result())
        if (i+1) % 50 == 0: print("probed", i+1, flush=True)

json.dump(results, open("repo_rest.json", "w"))
print("DONE", len(results))
