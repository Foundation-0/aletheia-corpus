#!/usr/bin/env python3
"""Fast GraphQL/REST PR review sweep for Foundation-0 + Wave-13/GPU PRs (It11, 2026-12-13 12:45Z)."""
import json
import os
import subprocess
import time
from datetime import datetime, timezone


def run_gh(args, retries=4):
    for attempt in range(retries):
        p = subprocess.run(["gh"] + args, capture_output=True, text=True)
        if p.returncode == 0:
            return p.stdout, None
        err = p.stderr.strip()
        if attempt + 1 < retries and any(tok in err for tok in ("502", "503", "504", "timeout", "EOF", "rate limit")):
            time.sleep(2 * (attempt + 1))
            continue
        return None, err
    return None, "exhausted retries"


def graphql(query, variables=None):
    args = ["api", "graphql", "-f", f"query={query}"]
    if variables:
        for k, v in variables.items():
            args.extend(["-F", f"{k}={v}"])
    out, err = run_gh(args)
    if err:
        raise RuntimeError(f"GraphQL error: {err}")
    return json.loads(out)


def main():
    t_0530 = datetime.fromisoformat("2026-12-13T05:30:00+00:00")
    t_1145 = datetime.fromisoformat("2026-12-13T11:45:00+00:00")

    prev_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it10_raw.json"
    prev_conflicting = set()
    prev_changes_req = set()
    if os.path.exists(prev_path):
        with open(prev_path) as f:
            prev = json.load(f)
        prev_conflicting = {(x["repo"], x["number"]) for x in prev.get("conflicting", [])}
        prev_changes_req = {(x["repo"], x["number"]) for x in prev.get("changes_requested", [])}

    # 1. Merged PRs in Foundation-0 since 2026-12-13T05:30:00Z
    q_merged = """
    query($cursor: String) {
      search(query: "org:Foundation-0 is:pr is:merged merged:>=2026-12-13T05:30:00Z sort:updated-desc", type: ISSUE, first: 100, after: $cursor) {
        issueCount
        pageInfo { hasNextPage endCursor }
        nodes {
          ... on PullRequest {
            repository { nameWithOwner }
            number
            title
            mergedAt
            url
            author { login }
            mergedBy { login }
          }
        }
      }
    }
    """
    merged_prs = []
    cursor = None
    while True:
        vars_ = {"cursor": cursor} if cursor else {}
        res = graphql(q_merged, vars_)
        s = res["data"]["search"]
        merged_prs.extend([n for n in s["nodes"] if n])
        if not s["pageInfo"]["hasNextPage"]:
            break
        cursor = s["pageInfo"]["endCursor"]

    merged_since_0530 = []
    merged_since_1145 = []
    for pr in merged_prs:
        mt = datetime.fromisoformat(pr["mergedAt"].replace("Z", "+00:00"))
        if mt >= t_0530:
            merged_since_0530.append(pr)
        if mt >= t_1145:
            merged_since_1145.append(pr)

    # 2. All open PRs in Foundation-0
    q_open = """
    query($cursor: String) {
      search(query: "org:Foundation-0 is:pr is:open sort:updated-desc", type: ISSUE, first: 25, after: $cursor) {
        issueCount
        pageInfo { hasNextPage endCursor }
        nodes {
          ... on PullRequest {
            repository { nameWithOwner }
            number
            title
            url
            createdAt
            updatedAt
            isDraft
            mergeable
            mergeStateStatus
            reviewDecision
            headRefName
            baseRefName
            headRefOid
            author { login }
            commits(last: 1) {
              nodes {
                commit {
                  statusCheckRollup {
                    state
                  }
                }
              }
            }
            latestReviews(last: 5) {
              nodes {
                author { login }
                state
                submittedAt
                body
              }
            }
            reviews(last: 10) {
              nodes {
                author { login }
                state
                submittedAt
                body
              }
            }
            comments(last: 5) {
              nodes {
                author { login }
                createdAt
                body
              }
            }
            reviewThreads(last: 15) {
              nodes {
                isResolved
                path
                line
                comments(last: 3) {
                  nodes {
                    author { login }
                    createdAt
                    body
                  }
                }
              }
            }
          }
        }
      }
    }
    """
    open_prs = []
    cursor = None
    while True:
        vars_ = {"cursor": cursor} if cursor else {}
        res = graphql(q_open, vars_)
        s = res["data"]["search"]
        open_prs.extend([n for n in s["nodes"] if n])
        if not s["pageInfo"]["hasNextPage"]:
            break
        cursor = s["pageInfo"]["endCursor"]

    fresh_items = []
    updated_since_1145 = []
    opened_since_1145 = []
    conflicting = []
    newly_conflicting = []
    changes_requested = []
    newly_changes_requested = []
    unknown_mergeable = []
    failing_ci_f0 = []

    for pr in open_prs:
        repo = pr["repository"]["nameWithOwner"]
        num = pr["number"]
        key = (repo, num)
        rd = pr.get("reviewDecision")
        m = pr.get("mergeable")
        ms = pr.get("mergeStateStatus")
        upd = pr.get("updatedAt")
        crt = pr.get("createdAt")
        author = (pr.get("author") or {}).get("login")
        c_nodes = (pr.get("commits") or {}).get("nodes") or []
        ci_state = None
        if c_nodes:
            rollup = c_nodes[0]["commit"].get("statusCheckRollup")
            if rollup:
                ci_state = rollup.get("state")

        fresh_events = []
        for r in pr.get("reviews", {}).get("nodes", []):
            if r and r.get("submittedAt"):
                dt = datetime.fromisoformat(r["submittedAt"].replace("Z", "+00:00"))
                if dt >= t_1145:
                    fresh_events.append({
                        "type": "review",
                        "author": (r.get("author") or {}).get("login"),
                        "state": r.get("state"),
                        "at": r["submittedAt"],
                        "snippet": (r.get("body") or "")[:300],
                    })
        for c in pr.get("comments", {}).get("nodes", []):
            if c and c.get("createdAt"):
                dt = datetime.fromisoformat(c["createdAt"].replace("Z", "+00:00"))
                if dt >= t_1145:
                    fresh_events.append({
                        "type": "comment",
                        "author": (c.get("author") or {}).get("login"),
                        "at": c["createdAt"],
                        "snippet": (c.get("body") or "")[:300],
                    })
        unresolved = 0
        for th in pr.get("reviewThreads", {}).get("nodes", []):
            if not th:
                continue
            if not th.get("isResolved"):
                unresolved += 1
            for tc in th.get("comments", {}).get("nodes", []):
                if tc and tc.get("createdAt"):
                    dt = datetime.fromisoformat(tc["createdAt"].replace("Z", "+00:00"))
                    if dt >= t_1145:
                        fresh_events.append({
                            "type": "inline",
                            "author": (tc.get("author") or {}).get("login"),
                            "at": tc["createdAt"],
                            "path": th.get("path"),
                            "line": th.get("line"),
                            "isResolved": th.get("isResolved"),
                            "snippet": (tc.get("body") or "")[:300],
                        })

        latest_zero_aska = None
        for r in pr.get("latestReviews", {}).get("nodes", []):
            if r and (r.get("author") or {}).get("login") == "zero-aska":
                latest_zero_aska = {
                    "state": r.get("state"),
                    "at": r.get("submittedAt"),
                    "snippet": (r.get("body") or "")[:200],
                }

        item = {
            "repo": repo,
            "number": num,
            "title": pr["title"],
            "author": author,
            "isDraft": pr["isDraft"],
            "createdAt": crt,
            "updatedAt": upd,
            "mergeable": m,
            "mergeStateStatus": ms,
            "reviewDecision": rd,
            "ci_state": ci_state,
            "unresolved_threads": unresolved,
            "headRefName": pr["headRefName"],
            "headRefOid": pr["headRefOid"],
            "latest_zero_aska": latest_zero_aska,
            "fresh_events": fresh_events,
        }
        if fresh_events:
            fresh_items.append(item)
        if upd and datetime.fromisoformat(upd.replace("Z", "+00:00")) >= t_1145:
            updated_since_1145.append(item)
        if crt and datetime.fromisoformat(crt.replace("Z", "+00:00")) >= t_1145:
            opened_since_1145.append(item)
        if m == "CONFLICTING":
            conflicting.append(item)
            if key not in prev_conflicting:
                newly_conflicting.append(item)
        elif m == "UNKNOWN":
            unknown_mergeable.append(item)
        if rd == "CHANGES_REQUESTED" or (latest_zero_aska and latest_zero_aska["state"] == "CHANGES_REQUESTED"):
            changes_requested.append(item)
            if key not in prev_changes_req:
                newly_changes_requested.append(item)
        if ci_state in ("FAILURE", "ERROR"):
            failing_ci_f0.append(item)

    # 3. Watched PRs detailed check (Wave-13/GPU + It10 watched)
    watched = [
        ("Foundation-0/bayt-al-hikma", 33),
        ("Foundation-0/math0", 102),
        ("aska-physical/optifab", 37),
        ("Moissanite-Labs/hone", 19),
        ("Moissanite-Labs/transverse-interp", 13),
        ("Moissanite-Labs/siliquant", 161),
        ("Moissanite-Labs/siliquant", 162),
        ("Moissanite-Labs/siliquant", 163),
        ("Foundation-0/f0", 86),
        ("Foundation-0/aletheia-corpus", 5),
        # Also keep It10 watched PRs in view
        ("Foundation-0/silic0n", 8),
        ("Foundation-0/math0", 100),
        ("Foundation-0/math0", 101),
        ("Foundation-0/gravity", 37),
        ("Foundation-0/spectral-inertia", 7),
        ("Foundation-0/ground0", 47),
        ("Foundation-0/continuum", 54),
        ("Foundation-0/continuum", 34),
    ]
    watched_results = []
    for repo, num in watched:
        out, err = run_gh([
            "pr", "view", str(num), "-R", repo, "--json",
            "state,mergedAt,isDraft,author,mergeable,mergeStateStatus,reviewDecision,headRefName,headRefOid,updatedAt,statusCheckRollup,latestReviews,comments"
        ])
        if err:
            watched_results.append({"repo": repo, "number": num, "error": err})
            continue
        d = json.loads(out)
        checks = []
        for c in d.get("statusCheckRollup") or []:
            checks.append({
                "name": c.get("name") or c.get("context"),
                "status": c.get("status"),
                "conclusion": c.get("conclusion") or c.get("state"),
            })
        recent_comments = [
            {
                "author": (cm.get("author") or {}).get("login"),
                "at": cm.get("createdAt"),
                "snippet": (cm.get("body") or "")[:150],
            }
            for cm in (d.get("comments") or [])
            if cm.get("createdAt") and datetime.fromisoformat(cm["createdAt"].replace("Z", "+00:00")) >= t_1145
        ]
        watched_results.append({
            "repo": repo,
            "number": num,
            "author": (d.get("author") or {}).get("login"),
            "state": d.get("state"),
            "mergedAt": d.get("mergedAt"),
            "updatedAt": d.get("updatedAt"),
            "mergeable": d.get("mergeable"),
            "mergeStateStatus": d.get("mergeStateStatus"),
            "reviewDecision": d.get("reviewDecision"),
            "headRefName": d.get("headRefName"),
            "headRefOid": (d.get("headRefOid") or "")[:10],
            "latestReviews": [
                {
                    "author": (r.get("author") or {}).get("login"),
                    "state": r.get("state"),
                    "at": r.get("submittedAt"),
                }
                for r in (d.get("latestReviews") or [])
            ],
            "recent_comments": recent_comments,
            "checks": checks,
        })

    # 4. Also check recently merged in Moissanite-Labs and aska-physical since 11:45Z
    other_merged = []
    for org in ("Moissanite-Labs", "aska-physical"):
        q_om = f'''
        query {{
          search(query: "org:{org} is:pr is:merged merged:>=2026-12-13T11:45:00Z", type: ISSUE, first: 30) {{
            nodes {{
              ... on PullRequest {{
                repository {{ nameWithOwner }}
                number
                title
                mergedAt
                author {{ login }}
                mergedBy {{ login }}
              }}
            }}
          }}
        }}
        '''
        res = graphql(q_om)
        for n in res["data"]["search"]["nodes"]:
            if n:
                other_merged.append(n)

    report = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "merged_since_0530_count": len(merged_since_0530),
        "merged_since_1145": [
            {
                "repo": p["repository"]["nameWithOwner"],
                "number": p["number"],
                "title": p["title"],
                "author": (p.get("author") or {}).get("login"),
                "mergedAt": p["mergedAt"],
                "mergedBy": (p.get("mergedBy") or {}).get("login"),
            }
            for p in merged_since_1145
        ],
        "other_orgs_merged_since_1145": [
            {
                "repo": p["repository"]["nameWithOwner"],
                "number": p["number"],
                "title": p["title"],
                "author": (p.get("author") or {}).get("login"),
                "mergedAt": p["mergedAt"],
                "mergedBy": (p.get("mergedBy") or {}).get("login"),
            }
            for p in other_merged
        ],
        "open_pr_count": len(open_prs),
        "opened_since_1145": [
            {"repo": x["repo"], "number": x["number"], "author": x["author"], "branch": x["headRefName"], "createdAt": x["createdAt"], "title": x["title"]}
            for x in opened_since_1145
        ],
        "updated_since_1145": [
            {"repo": x["repo"], "number": x["number"], "author": x["author"], "branch": x["headRefName"], "updatedAt": x["updatedAt"], "mergeable": x["mergeable"], "rd": x["reviewDecision"], "ci": x["ci_state"], "title": x["title"]}
            for x in updated_since_1145
        ],
        "fresh_items_since_1145": fresh_items,
        "conflicting": conflicting,
        "newly_conflicting": newly_conflicting,
        "unknown_mergeable_count": len(unknown_mergeable),
        "unknown_mergeable": [
            {"repo": x["repo"], "number": x["number"], "author": x["author"], "updatedAt": x["updatedAt"]}
            for x in unknown_mergeable
        ],
        "changes_requested_count": len(changes_requested),
        "newly_changes_requested": newly_changes_requested,
        "changes_requested": [
            {
                "repo": x["repo"],
                "number": x["number"],
                "author": x["author"],
                "mergeable": x["mergeable"],
                "updatedAt": x["updatedAt"],
                "latest_zero_aska": x["latest_zero_aska"],
                "fresh_events_count": len(x["fresh_events"]),
            }
            for x in changes_requested
        ],
        "failing_ci_f0": [
            {"repo": x["repo"], "number": x["number"], "author": x["author"], "branch": x["headRefName"], "updatedAt": x["updatedAt"], "ci": x["ci_state"], "title": x["title"]}
            for x in failing_ci_f0
        ],
        "watched": watched_results,
    }

    out_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it11_raw.json"
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)

    print(f"timestamp_utc: {report['timestamp_utc']}")
    print(f"merged_since_0530_count: {report['merged_since_0530_count']}")
    print(f"merged_since_1145_count: {len(report['merged_since_1145'])}")
    for m in report["merged_since_1145"]:
        print(f"  MERGED_F0: {m['repo']}#{m['number']} by {m['mergedBy']} (author={m['author']}) @ {m['mergedAt']} | {m['title'][:65]}")
    print(f"other_orgs_merged_since_1145 ({len(other_merged)}):")
    for m in report["other_orgs_merged_since_1145"]:
        print(f"  MERGED_OTHER: {m['repo']}#{m['number']} by {m['mergedBy']} (author={m['author']}) @ {m['mergedAt']} | {m['title'][:65]}")
    print(f"open_pr_count: {report['open_pr_count']}")
    print(f"opened_since_1145 ({len(opened_since_1145)}):")
    for x in opened_since_1145:
        print(f"  OPENED: {x['repo']}#{x['number']} author={x['author']} branch={x['headRefName']} @ {x['createdAt']} | {x['title'][:65]}")
    print(f"updated_since_1145 ({len(updated_since_1145)}):")
    for x in updated_since_1145:
        print(f"  UPDATED: {x['repo']}#{x['number']} author={x['author']} branch={x['headRefName']} upd={x['updatedAt']} m={x['mergeable']} rd={x['reviewDecision']} ci={x['ci_state']} | {x['title'][:55]}")
    print(f"conflicting ({len(conflicting)}), newly_conflicting ({len(newly_conflicting)}):")
    for x in newly_conflicting:
        print(f"  NEW_CONFLICT: {x['repo']}#{x['number']} author={x['author']} branch={x['headRefName']} created={x['createdAt']} upd={x['updatedAt']} | {x['title'][:55]}")
    print(f"unknown_mergeable_count: {len(unknown_mergeable)}")
    for x in unknown_mergeable[:15]:
        print(f"  UNKNOWN: {x['repo']}#{x['number']} author={x['author']} upd={x['updatedAt']}")
    print(f"changes_requested ({len(changes_requested)}), newly_changes_requested ({len(newly_changes_requested)}):")
    for x in newly_changes_requested:
        print(f"  NEW_CR: {x['repo']}#{x['number']} author={x['author']} branch={x['headRefName']} upd={x['updatedAt']} | {x['title'][:55]}")
    print(f"fresh_items_since_1145 ({len(fresh_items)}):")
    for x in fresh_items:
        print(f"  FRESH: {x['repo']}#{x['number']} author={x['author']} branch={x['headRefName']} rd={x['reviewDecision']} m={x['mergeable']} unres={x['unresolved_threads']}")
        for ev in x["fresh_events"]:
            print(f"    - [{ev['type']}] {ev['author']} @ {ev['at']} state={ev.get('state')} path={ev.get('path')}:{ev.get('line')} | {ev['snippet'][:140].replace(chr(10), ' ')}")
    print(f"failing_ci_f0 ({len(failing_ci_f0)}):")
    for x in failing_ci_f0[:25]:
        print(f"  FAIL_CI: {x['repo']}#{x['number']} author={x['author']} branch={x['headRefName']} upd={x['updatedAt'][:16]} ci={x['ci_state']} | {x['title'][:55]}")
    print(f"watched ({len(watched_results)}):")
    for w in watched_results:
        if "error" in w:
            print(f"  WATCHED {w['repo']}#{w['number']}: ERROR {w['error']}")
            continue
        chk_summary = {}
        non_ok = []
        for c in w["checks"]:
            k = c["conclusion"] or c["status"] or "NONE"
            chk_summary[k] = chk_summary.get(k, 0) + 1
            if k not in ("SUCCESS", "SKIPPED", "NEUTRAL"):
                non_ok.append(f"{c['name']}:{k}")
        revs = [(r["author"], r["state"], r["at"]) for r in w["latestReviews"]]
        print(f"  WATCHED {w['repo']}#{w['number']} ({w['headRefOid']}, {w['author']}): state={w['state']} mergedAt={w['mergedAt']} m={w['mergeable']} ms={w['mergeStateStatus']} rd={w['reviewDecision']} checks={chk_summary} non_ok={non_ok} revs={revs} recent_cm={len(w['recent_comments'])}")


if __name__ == "__main__":
    main()
