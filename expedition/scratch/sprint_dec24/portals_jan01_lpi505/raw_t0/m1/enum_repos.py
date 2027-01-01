import json, subprocess, concurrent.futures, sys

OWNERS = ["tavisrudd", "Zer0codestuff", "SerafimBatzoglou", "Stratum-Research-Group"]

def gh(*args):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True, timeout=60)
    if r.returncode != 0:
        return {"__error__": r.stderr.strip()[:200]}
    try:
        return json.loads(r.stdout)
    except Exception:
        return {"__error__": r.stdout[:200]}

# Step 1: full repo lists (paginated)
all_repos = {}
for owner in OWNERS:
    repos = []
    page = 1
    while True:
        d = gh("users/%s/repos?per_page=100&page=%d" % (owner, page))
        if isinstance(d, dict) or not d:
            break
        repos.extend(d)
        if len(d) < 100:
            break
        page += 1
    all_repos[owner] = repos
    print(owner, "repos:", len(repos), flush=True)

json.dump(all_repos, open("all_repos.json", "w"))

# Step 2: per-repo GraphQL: branches, open PRs, open issues
QUERY = """
query($owner:String!,$name:String!){
  repository(owner:$owner,name:$name){
    name
    defaultBranchRef{name target{oid}}
    branches(first:50){nodes{name}}
    pullRequests(states:OPEN,first:50){nodes{number,title,headRefName,url,updatedAt}}
    issues(states:OPEN,first:50){nodes{number,title,url,updatedAt}}
  }
}"""

def probe(repo):
    owner, name = repo["owner"]["login"], repo["name"]
    d = gh("graphql", "-f", "query=" + QUERY, "-F", "owner=" + owner, "-f", "name=" + name)
    tags = gh("repos/%s/%s/tags?per_page=100" % (owner, name))
    return {"owner": owner, "name": name, "gql": d, "tags": tags if isinstance(tags, list) else tags}

repos_flat = [r for rs in all_repos.values() for r in rs]
print("total repos:", len(repos_flat), flush=True)

results = []
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
    futs = {ex.submit(probe, r): r for r in repos_flat}
    for i, fut in enumerate(concurrent.futures.as_completed(futs)):
        results.append(fut.result())
        if (i+1) % 25 == 0:
            print("probed", i+1, flush=True)

json.dump(results, open("repo_detail.json", "w"))
print("DONE", len(results))
