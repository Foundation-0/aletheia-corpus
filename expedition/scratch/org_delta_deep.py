#!/usr/bin/env python3
"""Deep excavation of all updated Foundation-0 and Moissanite-Labs repos since 2026-12-07T00:00:00Z."""

import json
import subprocess
import sys
from pathlib import Path
from urllib.parse import quote

CUTOFF = "2026-12-07T00:00:00Z"
CACHE = Path.home() / ".cache" / "org_delta"


def gh_api(endpoint: str, paginate: bool = False):
    cmd = ["gh", "api"]
    if paginate:
        cmd.append("--paginate")
    cmd.append(endpoint)
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        return {"_error": res.stderr.strip(), "_rc": res.returncode}
    if not res.stdout.strip():
        return []
    try:
        return json.loads(res.stdout)
    except json.JSONDecodeError:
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


def gh_graphql(query: str, variables: dict):
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in variables.items():
        if isinstance(v, int):
            cmd.extend(["-F", f"{k}={v}"])
        else:
            cmd.extend(["-f", f"{k}={v}"])
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        return {"_error": res.stderr.strip(), "_rc": res.returncode}
    return json.loads(res.stdout)


GQL_BRANCHES = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    refs(refPrefix: "refs/heads/", first: 100, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes {
        name
        target {
          ... on Commit {
            oid
            committedDate
            authoredDate
            messageHeadline
            author { name email user { login } }
          }
        }
      }
    }
  }
}
"""


def get_all_branches_gql(owner: str, name: str):
    nodes = []
    cursor = None
    while True:
        vars_d = {"owner": owner, "name": name}
        if cursor:
            vars_d["cursor"] = cursor
        res = gh_graphql(GQL_BRANCHES, vars_d)
        if "_error" in res:
            return {"_error": res["_error"]}
        refs = res["data"]["repository"]["refs"]
        nodes.extend(refs["nodes"])
        if not refs["pageInfo"]["hasNextPage"]:
            break
        cursor = refs["pageInfo"]["endCursor"]
    return nodes


def excavate_repo(repo_full: str, default_branch: str):
    owner, name = repo_full.split("/", 1)
    out = {
        "repo": repo_full,
        "default_branch": default_branch,
    }

    # 1. Commits on default branch since cutoff
    commits_main = gh_api(
        f"/repos/{repo_full}/commits?sha={quote(default_branch, safe='')}&since={CUTOFF}&per_page=100",
        paginate=True,
    )
    out["main_commits_since_cutoff"] = commits_main if isinstance(commits_main, list) else commits_main

    # 2. All branches via GraphQL + compare against default_branch for branches >= CUTOFF or open PRs
    branches = get_all_branches_gql(owner, name)
    out["total_branches"] = len(branches) if isinstance(branches, list) else None
    recent_branches = []
    if isinstance(branches, list):
        for b in branches:
            bname = b["name"]
            tgt = b.get("target") or {}
            cdate = tgt.get("committedDate") or ""
            adate = tgt.get("authoredDate") or ""
            if bname != default_branch and (cdate >= CUTOFF or adate >= CUTOFF):
                comp = gh_api(
                    f"/repos/{repo_full}/compare/{quote(default_branch, safe='')}...{quote(bname, safe='')}"
                )
                comp_summary = None
                if isinstance(comp, dict) and "_error" not in comp:
                    comp_summary = {
                        "status": comp.get("status"),
                        "ahead_by": comp.get("ahead_by"),
                        "behind_by": comp.get("behind_by"),
                        "total_commits": comp.get("total_commits"),
                        "commits": [
                            {
                                "sha": c["sha"][:10],
                                "date": c["commit"]["committer"]["date"],
                                "author": (c.get("author") or {}).get("login") or c["commit"]["author"]["name"],
                                "msg": c["commit"]["message"].splitlines()[0],
                            }
                            for c in (comp.get("commits") or [])
                        ],
                    }
                recent_branches.append({
                    "name": bname,
                    "oid": (tgt.get("oid") or "")[:12],
                    "committedDate": cdate,
                    "authoredDate": adate,
                    "author": ((tgt.get("author") or {}).get("user") or {}).get("login")
                    or (tgt.get("author") or {}).get("name"),
                    "headline": tgt.get("messageHeadline"),
                    "compare_vs_default": comp_summary,
                })
    out["recent_non_default_branches"] = recent_branches
    out["all_branches_raw"] = branches

    # 3. PRs: ALL open PRs + recently updated closed/merged PRs
    open_prs = gh_api(f"/repos/{repo_full}/pulls?state=open&sort=updated&direction=desc&per_page=100", paginate=True)
    closed_prs_page1 = gh_api(
        f"/repos/{repo_full}/pulls?state=closed&sort=updated&direction=desc&per_page=100", paginate=False
    )
    recent_closed_prs = (
        [p for p in closed_prs_page1 if (p.get("updated_at") or "") >= CUTOFF or (p.get("closed_at") or "") >= CUTOFF]
        if isinstance(closed_prs_page1, list)
        else closed_prs_page1
    )

    pr_map = {}
    if isinstance(open_prs, list):
        for p in open_prs:
            pr_map[p["number"]] = p
    if isinstance(recent_closed_prs, list):
        for p in recent_closed_prs:
            pr_map[p["number"]] = p

    pr_details = []
    for num in sorted(pr_map.keys(), reverse=True):
        p = pr_map[num]
        is_recent = (p.get("updated_at") or "") >= CUTOFF or (p.get("created_at") or "") >= CUTOFF
        detail = {
            "number": num,
            "state": p["state"],
            "draft": p.get("draft"),
            "title": p["title"],
            "user": (p.get("user") or {}).get("login"),
            "author_association": p.get("author_association"),
            "created_at": p.get("created_at"),
            "updated_at": p.get("updated_at"),
            "closed_at": p.get("closed_at"),
            "merged_at": p.get("merged_at"),
            "head_ref": (p.get("head") or {}).get("ref"),
            "head_sha": ((p.get("head") or {}).get("sha") or "")[:12],
            "head_repo": ((p.get("head") or {}).get("repo") or {}).get("full_name"),
            "base_ref": (p.get("base") or {}).get("ref"),
            "requested_reviewers": [u["login"] for u in (p.get("requested_reviewers") or [])],
            "requested_teams": [t["slug"] for t in (p.get("requested_teams") or [])],
            "assignees": [u["login"] for u in (p.get("assignees") or [])],
            "labels": [lb["name"] for lb in (p.get("labels") or [])],
            "recent_activity": is_recent,
        }
        # Fetch full PR object (mergeable, additions, deletions, commits, etc.), reviews, check-runs if open or recent
        full_p = gh_api(f"/repos/{repo_full}/pulls/{num}")
        if isinstance(full_p, dict) and "_error" not in full_p:
            detail["mergeable_state"] = full_p.get("mergeable_state")
            detail["mergeable"] = full_p.get("mergeable")
            detail["commits_count"] = full_p.get("commits")
            detail["changed_files"] = full_p.get("changed_files")
            detail["additions"] = full_p.get("additions")
            detail["deletions"] = full_p.get("deletions")
            detail["comments_count"] = full_p.get("comments")
            detail["review_comments_count"] = full_p.get("review_comments")
        if is_recent or p["state"] == "open":
            revs = gh_api(f"/repos/{repo_full}/pulls/{num}/reviews?per_page=100")
            if isinstance(revs, list):
                detail["reviews_since_cutoff"] = [
                    {
                        "id": r["id"],
                        "user": (r.get("user") or {}).get("login"),
                        "author_association": r.get("author_association"),
                        "state": r.get("state"),
                        "submitted_at": r.get("submitted_at"),
                        "body": (r.get("body") or "")[:400],
                    }
                    for r in revs
                    if (r.get("submitted_at") or "") >= CUTOFF
                ]
                detail["all_reviews_summary"] = [
                    {
                        "user": (r.get("user") or {}).get("login"),
                        "state": r.get("state"),
                        "submitted_at": r.get("submitted_at"),
                    }
                    for r in revs
                ]
            head_sha_full = (p.get("head") or {}).get("sha")
            if head_sha_full:
                crs = gh_api(f"/repos/{repo_full}/commits/{head_sha_full}/check-runs?per_page=100")
                if isinstance(crs, dict) and "check_runs" in crs:
                    detail["head_check_runs"] = [
                        {
                            "name": c["name"],
                            "status": c["status"],
                            "conclusion": c["conclusion"],
                            "completed_at": c.get("completed_at"),
                        }
                        for c in crs["check_runs"]
                    ]
        pr_details.append(detail)
    out["prs"] = pr_details

    # 4. Issues updated since cutoff (excluding PRs or marking them)
    issues_recent = gh_api(
        f"/repos/{repo_full}/issues?state=all&since={CUTOFF}&sort=updated&direction=desc&per_page=100",
        paginate=True,
    )
    out["issues_and_prs_since_cutoff"] = (
        [
            {
                "number": it["number"],
                "is_pr": "pull_request" in it,
                "state": it["state"],
                "title": it["title"],
                "user": (it.get("user") or {}).get("login"),
                "author_association": it.get("author_association"),
                "created_at": it.get("created_at"),
                "updated_at": it.get("updated_at"),
                "closed_at": it.get("closed_at"),
                "comments": it.get("comments"),
            }
            for it in issues_recent
            if (it.get("updated_at") or "") >= CUTOFF
        ]
        if isinstance(issues_recent, list)
        else issues_recent
    )

    # 5. Comments since cutoff: issue comments, PR review comments, commit comments
    ic = gh_api(f"/repos/{repo_full}/issues/comments?since={CUTOFF}&per_page=100", paginate=True)
    out["issue_comments_since_cutoff"] = (
        [
            {
                "id": c["id"],
                "issue_url": c["issue_url"],
                "issue_num": int(c["issue_url"].rstrip("/").split("/")[-1]),
                "user": (c.get("user") or {}).get("login"),
                "author_association": c.get("author_association"),
                "created_at": c.get("created_at"),
                "updated_at": c.get("updated_at"),
                "body": (c.get("body") or "")[:1200],
            }
            for c in ic
            if (c.get("created_at") or "") >= CUTOFF or (c.get("updated_at") or "") >= CUTOFF
        ]
        if isinstance(ic, list)
        else ic
    )
    pc = gh_api(f"/repos/{repo_full}/pulls/comments?since={CUTOFF}&per_page=100", paginate=True)
    out["pull_review_comments_since_cutoff"] = (
        [
            {
                "id": c["id"],
                "pull_request_url": c.get("pull_request_url"),
                "pr_num": int(c["pull_request_url"].rstrip("/").split("/")[-1]) if c.get("pull_request_url") else None,
                "path": c.get("path"),
                "line": c.get("line"),
                "user": (c.get("user") or {}).get("login"),
                "author_association": c.get("author_association"),
                "created_at": c.get("created_at"),
                "updated_at": c.get("updated_at"),
                "body": (c.get("body") or "")[:1200],
            }
            for c in pc
            if (c.get("created_at") or "") >= CUTOFF or (c.get("updated_at") or "") >= CUTOFF
        ]
        if isinstance(pc, list)
        else pc
    )
    cc = gh_api(f"/repos/{repo_full}/comments?per_page=100", paginate=False)
    out["commit_comments_since_cutoff"] = (
        [
            {
                "id": c["id"],
                "commit_id": c.get("commit_id"),
                "user": (c.get("user") or {}).get("login"),
                "created_at": c.get("created_at"),
                "body": (c.get("body") or "")[:800],
            }
            for c in cc
            if (c.get("created_at") or "") >= CUTOFF
        ]
        if isinstance(cc, list)
        else cc
    )

    # 6. CI runs since cutoff + default branch head check runs
    runs = gh_api(f"/repos/{repo_full}/actions/runs?created=%3E%3D{CUTOFF}&per_page=100", paginate=False)
    if isinstance(runs, dict) and "workflow_runs" in runs:
        out["workflow_runs_since_cutoff"] = [
            {
                "id": r["id"],
                "name": r.get("name"),
                "event": r.get("event"),
                "head_branch": r.get("head_branch"),
                "head_sha": (r.get("head_sha") or "")[:12],
                "status": r.get("status"),
                "conclusion": r.get("conclusion"),
                "created_at": r.get("created_at"),
                "updated_at": r.get("updated_at"),
                "actor": (r.get("actor") or {}).get("login"),
                "html_url": r.get("html_url"),
            }
            for r in runs["workflow_runs"]
        ]
    else:
        out["workflow_runs_since_cutoff"] = runs

    # 7. Security / secret / dependabot / code-scanning alerts
    for alert_kind in ["dependabot/alerts", "code-scanning/alerts", "secret-scanning/alerts"]:
        key = alert_kind.replace("/", "_").replace("-", "_")
        res = gh_api(f"/repos/{repo_full}/{alert_kind}?state=open&per_page=100")
        if isinstance(res, list):
            out[key] = {"count": len(res), "items": res[:20]}
        else:
            out[key] = res

    return out


def main():
    summary_path = CACHE / "gql_scan_summary.json"
    if not summary_path.exists():
        print("Run org_delta_fetch.py first", file=sys.stderr)
        sys.exit(1)
    summary = json.loads(summary_path.read_text())
    results = {}
    for org, info in summary.items():
        for r in info["updated_repos"]:
            repo_full = r["nameWithOwner"]
            def_branch = r["defaultBranch"] or "main"
            print(f"Excavating {repo_full} (def={def_branch})...", flush=True)
            data = excavate_repo(repo_full, def_branch)
            results[repo_full] = data
            safe_name = repo_full.replace("/", "__")
            (CACHE / f"repo_{safe_name}.json").write_text(json.dumps(data, indent=2))
            mc = data["main_commits_since_cutoff"]
            mc_n = len(mc) if isinstance(mc, list) else mc
            rb_n = len(data["recent_non_default_branches"])
            open_n = len([p for p in data["prs"] if p["state"] == "open"])
            rec_pr_n = len([p for p in data["prs"] if p["recent_activity"]])
            ic_n = len(data["issue_comments_since_cutoff"]) if isinstance(data["issue_comments_since_cutoff"], list) else "?"
            pc_n = len(data["pull_review_comments_since_cutoff"]) if isinstance(data["pull_review_comments_since_cutoff"], list) else "?"
            wr = data["workflow_runs_since_cutoff"]
            wr_fail = len([w for w in wr if w.get("conclusion") not in (None, "success", "skipped", "neutral")]) if isinstance(wr, list) else "?"
            wr_tot = len(wr) if isinstance(wr, list) else "?"
            print(
                f"  done: main_commits={mc_n} recent_branches={rb_n}/{data['total_branches']} "
                f"openPRs={open_n} recentPRs={rec_pr_n} ic={ic_n} pc={pc_n} ci={wr_fail}/{wr_tot}_fail"
            )
    (CACHE / "all_excavated.json").write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()