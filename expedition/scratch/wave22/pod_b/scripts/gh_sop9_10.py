#!/usr/bin/env python3
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b"
RAW = os.path.join(BASE, "raw")
os.makedirs(RAW, exist_ok=True)


def gh_api(ep):
    r = subprocess.run(["gh", "api", "--paginate", ep], capture_output=True, text=True)
    if r.returncode != 0:
        return {"error": r.stderr.strip(), "ep": ep}
    s = r.stdout.strip()
    if not s:
        return []
    try:
        return json.loads(s)
    except Exception:
        out = []
        dec = json.JSONDecoder()
        idx = 0
        while idx < len(s):
            obj, end = dec.raw_decode(s, idx)
            if isinstance(obj, list):
                out.extend(obj)
            else:
                out.append(obj)
            idx = end
            while idx < len(s) and s[idx].isspace():
                idx += 1
        return out


def gh_graphql(query):
    r = subprocess.run(["gh", "api", "graphql", "-f", f"query={query}"], capture_output=True, text=True)
    if r.returncode != 0:
        return {"error": r.stderr.strip()}
    try:
        return json.loads(r.stdout)
    except Exception as e:
        return {"error": str(e), "raw": r.stdout[:500]}


def scan_org_or_user_graphql(login, is_org=False):
    owner_kind = "organization" if is_org else "user"
    repos = []
    cursor = None
    while True:
        after = f', after: "{cursor}"' if cursor else ""
        q = f'''
        {{
          {owner_kind}(login: "{login}") {{
            repositories(first: 50, privacy: PUBLIC{after}, orderBy: {{field: PUSHED_AT, direction: DESC}}) {{
              pageInfo {{ hasNextPage endCursor }}
              nodes {{
                name
                nameWithOwner
                description
                url
                isFork
                isArchived
                pushedAt
                stargazerCount
                forkCount
                primaryLanguage {{ name }}
                licenseInfo {{ spdxId }}
                defaultBranchRef {{ name }}
                refs(refPrefix: "refs/heads/", first: 30) {{
                  totalCount
                  nodes {{ name target {{ oid }} }}
                }}
                openPRs: pullRequests(states: [OPEN], first: 20) {{
                  totalCount
                  nodes {{ number title url state headRefName baseRefName createdAt author {{ login }} }}
                }}
                closedPRs: pullRequests(states: [CLOSED, MERGED], first: 20, orderBy: {{field: UPDATED_AT, direction: DESC}}) {{
                  totalCount
                  nodes {{ number title url state headRefName baseRefName createdAt mergedAt }}
                }}
                issues(states: [OPEN, CLOSED], first: 15, orderBy: {{field: UPDATED_AT, direction: DESC}}) {{
                  totalCount
                  nodes {{ number title state url createdAt }}
                }}
              }}
            }}
          }}
        }}
        '''
        res = gh_graphql(q)
        if "error" in res or "errors" in res:
            return {"error": res, "partial": repos}
        block = res["data"][owner_kind]["repositories"]
        repos.extend(block["nodes"])
        if not block["pageInfo"]["hasNextPage"]:
            break
        cursor = block["pageInfo"]["endCursor"]
    return repos


def fetch_molt_files():
    targets = [
        "README.md",
        "language_tasks/BlaGPT/README.md",
        "language_tasks/BlaGPT/README_UMOLT.md",
        "language_tasks/BlaGPT/UMOLT_UPSTREAM.json",
        "language_tasks/BlaGPT/bla_gpt/u_molt.py",
        "language_tasks/BlaGPT/bla_gpt/model_registers.py",
        "language_tasks/BlaGPT/bla_gpt/best_model_config.py",
        "language_tasks/BlaGPT/configs/umolt_s.json",
        "language_tasks/BlaGPT/ar/full_train/overlays/E8_NOTE.md",
        "language_tasks/BlaGPT/ar/full_train/combined_keeps.json",
        "language_tasks/BlaGPT/ar/best_config.json",
        "language_tasks/BlaGPT/techniques/README.md",
        "language_tasks/BlaGPT/tests/test_mola_triton.py",
        "libs/mola_triton/__init__.py",
    ]
    os.makedirs(os.path.join(RAW, "molt_files"), exist_ok=True)
    import base64

    def get_file(p):
        data = gh_api(f"repos/hustvl/MoLT/contents/{p}")
        if isinstance(data, dict) and "content" in data:
            raw = base64.b64decode(data["content"]).decode("utf-8", errors="replace")
            out_p = os.path.join(RAW, "molt_files", p.replace("/", "__"))
            open(out_p, "w").write(raw)
            return p, len(raw), "OK"
        return p, 0, str(data)[:120]

    with ThreadPoolExecutor(max_workers=8) as ex:
        res = list(ex.map(get_file, targets))
    print("=== MoLT key files fetched ===")
    for p, sz, st in res:
        print(f"  {st:4s} {sz:6d} B  {p}")

    # Also commits & contributors of hustvl/MoLT
    commits = gh_api("repos/hustvl/MoLT/commits?per_page=100")
    contribs = gh_api("repos/hustvl/MoLT/contributors?per_page=100")
    open(os.path.join(RAW, "molt_commits.json"), "w").write(json.dumps(commits, indent=2))
    open(os.path.join(RAW, "molt_contributors.json"), "w").write(json.dumps(contribs, indent=2))
    print("MoLT commits:", len(commits) if isinstance(commits, list) else commits)
    if isinstance(commits, list):
        for c in commits[:15]:
            sha = c["sha"][:8]
            msg = c["commit"]["message"].splitlines()[0][:80]
            auth = c["commit"]["author"]["name"]
            print(f"  {sha} | {auth} | {msg}")


if __name__ == "__main__":
    fetch_molt_files()
    out = {}
    for login, is_org in [
        ("hustvl", True),
        ("Shiweiliuiiiiiii", False),
        ("wenhaochai", False),
        ("WEI-Lab", True),
    ]:
        res = scan_org_or_user_graphql(login, is_org=is_org)
        out[login] = res
        if isinstance(res, list):
            non_main = [
                (r["name"], [b["name"] for b in r["refs"]["nodes"] if b["name"] != (r["defaultBranchRef"] or {}).get("name")])
                for r in res
                if any(b["name"] != (r["defaultBranchRef"] or {}).get("name") for b in r["refs"]["nodes"])
            ]
            open_prs = [(r["name"], r["openPRs"]["totalCount"]) for r in res if r["openPRs"]["totalCount"] > 0]
            print(f"\n=== GraphQL SOP-9/10: {login} ({len(res)} public repos) ===")
            print(f"  Repos with non-default branches ({len(non_main)}): {non_main[:25]}")
            print(f"  Repos with open PRs ({len(open_prs)}): {open_prs[:25]}")
        else:
            print(f"\n=== GraphQL {login} error/note ===", str(res)[:300])
    open(os.path.join(RAW, "gh_graphql_portfolios.json"), "w").write(json.dumps(out, indent=2))
