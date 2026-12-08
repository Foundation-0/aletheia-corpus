#!/usr/bin/env python3
"""Excavate all Foundation-0 and Moissanite-Labs updates since 2026-12-07T00:00:00Z."""

import json
import subprocess
import sys
from pathlib import Path

CUTOFF = "2026-12-07T00:00:00Z"
ORGS = ["Foundation-0", "Moissanite-Labs"]
CACHE = Path.home() / ".cache" / "org_delta"


def gh_api(endpoint: str, paginate: bool = False, graphql_query: str | None = None, variables: dict | None = None):
    cmd = ["gh", "api"]
    if paginate:
        cmd.append("--paginate")
    if graphql_query is not None:
        cmd.extend(["graphql", "-f", f"query={graphql_query}"])
        if variables:
            for k, v in variables.items():
                if isinstance(v, int):
                    cmd.extend(["-F", f"{k}={v}"])
                else:
                    cmd.extend(["-f", f"{k}={v}"])
    else:
        cmd.append(endpoint)
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        return {"_error": res.stderr.strip(), "_rc": res.returncode}
    if not res.stdout.strip():
        return []
    try:
        return json.loads(res.stdout)
    except json.JSONDecodeError:
        # Handle concatenated JSON pages from --paginate if needed
        items = []
        dec = json.JSONDecoder()
        s = res.stdout.strip()
        idx = 0
        while idx < len(s):
            obj, end = dec.raw_decode(s, idx)
            if isinstance(obj, list):
                items.extend(obj)
            else:
                items.append(obj)
            idx = end
            while idx < len(s) and s[idx].isspace():
                idx += 1
        return items


GQL_ORG_REPOS = """
query($org: String!, $cursor: String) {
  organization(login: $org) {
    repositories(first: 25, after: $cursor, orderBy: {field: PUSHED_AT, direction: DESC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        nameWithOwner
        isPrivate
        isArchived
        pushedAt
        updatedAt
        defaultBranchRef {
          name
          target { ... on Commit { oid committedDate messageHeadline author { name user { login } } } }
        }
        pullRequests(first: 15, orderBy: {field: UPDATED_AT, direction: DESC}) {
          nodes {
            number
            title
            state
            isDraft
            createdAt
            updatedAt
            mergedAt
            closedAt
            headRefName
            baseRefName
            author { login }
          }
        }
        issues(first: 15, orderBy: {field: UPDATED_AT, direction: DESC}) {
          nodes {
            number
            title
            state
            createdAt
            updatedAt
            closedAt
            author { login }
          }
        }
      }
    }
  }
}
"""


def scan_org_graphql():
    CACHE.mkdir(parents=True, exist_ok=True)
    summary = {}
    for org in ORGS:
        repos = []
        cursor = None
        while True:
            vars_dict = {"org": org}
            if cursor:
                vars_dict["cursor"] = cursor
            data = gh_api("", graphql_query=GQL_ORG_REPOS, variables=vars_dict)
            if "_error" in data:
                print(f"ERROR querying {org}: {data['_error']}", file=sys.stderr)
                break
            conn = data["data"]["organization"]["repositories"]
            repos.extend(conn["nodes"])
            if not conn["pageInfo"]["hasNextPage"]:
                break
            cursor = conn["pageInfo"]["endCursor"]
        (CACHE / f"{org}_gql_repos.json").write_text(json.dumps(repos, indent=2))

        updated_repos = []
        for r in repos:
            pa = r.get("pushedAt") or ""
            ua = r.get("updatedAt") or ""
            recent_prs = [p for p in r["pullRequests"]["nodes"] if (p.get("updatedAt") or "") >= CUTOFF]
            recent_issues = [i for i in r["issues"]["nodes"] if (i.get("updatedAt") or "") >= CUTOFF]
            if pa >= CUTOFF or ua >= CUTOFF or recent_prs or recent_issues:
                updated_repos.append({
                    "nameWithOwner": r["nameWithOwner"],
                    "isPrivate": r["isPrivate"],
                    "pushedAt": pa,
                    "updatedAt": ua,
                    "defaultBranch": (r.get("defaultBranchRef") or {}).get("name"),
                    "openPrCount": len([p for p in r["pullRequests"]["nodes"] if p["state"] == "OPEN"]),
                    "recentPrs": recent_prs,
                    "recentIssues": recent_issues,
                })
        summary[org] = {
            "total_repos": len(repos),
            "updated_repos": updated_repos,
        }
    (CACHE / "gql_scan_summary.json").write_text(json.dumps(summary, indent=2))
    for org, info in summary.items():
        print(f"ORG {org}: total={info['total_repos']}, active_since_cutoff={len(info['updated_repos'])}")
        for r in info["updated_repos"]:
            print(
                f"  {r['nameWithOwner']} (priv={r['isPrivate']}, def={r['defaultBranch']}) "
                f"pushed={r['pushedAt']} upd={r['updatedAt']} "
                f"openPRs={r['openPrCount']} recentPRs={len(r['recentPrs'])} recentIssues={len(r['recentIssues'])}"
            )


if __name__ == "__main__":
    scan_org_graphql()