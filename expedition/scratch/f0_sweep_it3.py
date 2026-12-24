import json
import subprocess
import sys
from datetime import datetime, timezone

def run_gh(args):
    p = subprocess.run(["gh"] + args, capture_output=True, text=True)
    if p.returncode != 0:
        return None, p.stderr.strip()
    return p.stdout, None

def graphql(query, variables=None):
    args = ["api", "graphql", "-f", f"query={query}"]
    if variables:
        for k, v in variables.items():
            args.extend(["-F", f"{k}={v}"])
    out, err = run_gh(args)
    if err:
        raise RuntimeError(f"GraphQL error: {err}")
    return json.loads(out)

# 1. Search merged PRs in Foundation-0 since 2026-12-13T05:30:00Z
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
    merged_prs.extend(s["nodes"])
    if not s["pageInfo"]["hasNextPage"]:
        break
    cursor = s["pageInfo"]["endCursor"]

t_0530 = datetime.fromisoformat("2026-12-13T05:30:00+00:00")
t_0649 = datetime.fromisoformat("2026-12-13T06:49:00+00:00")
t_0645 = datetime.fromisoformat("2026-12-13T06:45:00+00:00")

merged_since_0530 = []
merged_since_0649 = []
for pr in merged_prs:
    if not pr:
        continue
    mt = datetime.fromisoformat(pr["mergedAt"].replace("Z", "+00:00"))
    if mt >= t_0530:
        merged_since_0530.append(pr)
    if mt >= t_0649:
        merged_since_0649.append(pr)

# 2. Search ALL open PRs in Foundation-0
q_open = """
query($cursor: String) {
  search(query: "org:Foundation-0 is:pr is:open sort:updated-desc", type: ISSUE, first: 50, after: $cursor) {
    issueCount
    pageInfo { hasNextPage endCursor }
    nodes {
      ... on PullRequest {
        repository { nameWithOwner }
        number
        title
        url
        updatedAt
        isDraft
        mergeable
        mergeStateStatus
        reviewDecision
        headRefName
        baseRefName
        author { login }
        latestReviews(last: 10) {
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
        comments(last: 10) {
          nodes {
            author { login }
            createdAt
            body
          }
        }
        reviewThreads(last: 20) {
          nodes {
            isResolved
            path
            line
            comments(last: 5) {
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

actionable = []
all_open_summary = []
for pr in open_prs:
    repo = pr["repository"]["nameWithOwner"]
    num = pr["number"]
    rd = pr.get("reviewDecision")
    m = pr.get("mergeable")
    ms = pr.get("mergeStateStatus")

    fresh_events = []
    for r in pr.get("reviews", {}).get("nodes", []):
        if r and r.get("submittedAt"):
            dt = datetime.fromisoformat(r["submittedAt"].replace("Z", "+00:00"))
            if dt >= t_0645:
                fresh_events.append({
                    "type": "review",
                    "author": (r.get("author") or {}).get("login"),
                    "state": r.get("state"),
                    "at": r["submittedAt"],
                    "snippet": (r.get("body") or "")[:200],
                })
    for c in pr.get("comments", {}).get("nodes", []):
        if c and c.get("createdAt"):
            dt = datetime.fromisoformat(c["createdAt"].replace("Z", "+00:00"))
            if dt >= t_0645:
                fresh_events.append({
                    "type": "comment",
                    "author": (c.get("author") or {}).get("login"),
                    "at": c["createdAt"],
                    "snippet": (c.get("body") or "")[:200],
                })
    unresolved_threads = 0
    for th in pr.get("reviewThreads", {}).get("nodes", []):
        if not th:
            continue
        if not th.get("isResolved"):
            unresolved_threads += 1
        for tc in th.get("comments", {}).get("nodes", []):
            if tc and tc.get("createdAt"):
                dt = datetime.fromisoformat(tc["createdAt"].replace("Z", "+00:00"))
                if dt >= t_0645:
                    fresh_events.append({
                        "type": "inline",
                        "author": (tc.get("author") or {}).get("login"),
                        "at": tc["createdAt"],
                        "path": th.get("path"),
                        "line": th.get("line"),
                        "isResolved": th.get("isResolved"),
                        "snippet": (tc.get("body") or "")[:200],
                    })

    summary = {
        "repo": repo,
        "number": num,
        "title": pr["title"],
        "isDraft": pr["isDraft"],
        "mergeable": m,
        "mergeStateStatus": ms,
        "reviewDecision": rd,
        "unresolved_threads": unresolved_threads,
        "headRefName": pr["headRefName"],
        "baseRefName": pr["baseRefName"],
        "fresh_events": fresh_events,
    }
    all_open_summary.append(summary)
    if rd == "CHANGES_REQUESTED" or m == "CONFLICTING" or fresh_events or "overdue-data" in repo:
        actionable.append(summary)

# 3. Check Wave-12 PR checks
wave12 = [
    ("Moissanite-Labs/hone", 17),
    ("Moissanite-Labs/hone", 18),
    ("Moissanite-Labs/siliquant", 159),
    ("Foundation-0/spectral-inertia", 6),
    ("Foundation-0/math0", 99),
    ("Foundation-0/math0", 100),
    ("Moissanite-Labs/transverse-interp", 12),
    ("Moissanite-Labs/silikernels", 31),
    ("Moissanite-Labs/holosphere", 27),
]

wave12_results = []
for repo, num in wave12:
    out, err = run_gh(["pr", "view", str(num), "-R", repo, "--json", "state,mergeable,mergeStateStatus,reviewDecision,statusCheckRollup"])
    if err:
        wave12_results.append({"repo": repo, "number": num, "error": err})
        continue
    d = json.loads(out)
    checks = []
    for c in d.get("statusCheckRollup") or []:
        checks.append({
            "name": c.get("name") or c.get("context"),
            "status": c.get("status"),
            "conclusion": c.get("conclusion") or c.get("state"),
        })
    wave12_results.append({
        "repo": repo,
        "number": num,
        "state": d.get("state"),
        "mergeable": d.get("mergeable"),
        "mergeStateStatus": d.get("mergeStateStatus"),
        "reviewDecision": d.get("reviewDecision"),
        "checks": checks,
    })

report = {
    "timestamp_utc": datetime.now(timezone.utc).isoformat(),
    "merged_since_0530_count": len(merged_since_0530),
    "merged_since_0649_count": len(merged_since_0649),
    "merged_since_0649": [
        {"repo": p["repository"]["nameWithOwner"], "number": p["number"], "title": p["title"], "mergedAt": p["mergedAt"]}
        for p in sorted(merged_since_0649, key=lambda x: x["mergedAt"], reverse=True)
    ],
    "open_prs_count": len(open_prs),
    "actionable_or_watched": actionable,
    "all_open_brief": [
        {
            "pr": f"{x['repo']}#{x['number']}",
            "rd": x["reviewDecision"],
            "m": x["mergeable"],
            "ms": x["mergeStateStatus"],
            "unres": x["unresolved_threads"],
            "fresh": len(x["fresh_events"]),
            "draft": x["isDraft"],
        }
        for x in all_open_summary
    ],
    "wave12": wave12_results,
}

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it3_raw.json", "w") as f:
    json.dump(report, f, indent=2)

print(f"MERGED_SINCE_0530={len(merged_since_0530)}")
print(f"MERGED_SINCE_0649={len(merged_since_0649)}")
for p in report["merged_since_0649"]:
    print(f"  NEW_MERGED: {p['repo']}#{p['number']} @ {p['mergedAt']} | {p['title'][:80]}")
print(f"OPEN_PRS={len(open_prs)}")
print(f"ACTIONABLE_OR_WATCHED={len(actionable)}")
for x in actionable:
    print(f"  ACT: {x['repo']}#{x['number']} rd={x['reviewDecision']} m={x['mergeable']} ms={x['mergeStateStatus']} unres={x['unresolved_threads']} fresh={len(x['fresh_events'])} | {x['title'][:60]}")
print("WAVE12:")
for w in wave12_results:
    if "error" in w:
        print(f"  W12: {w['repo']}#{w['number']} ERR={w['error']}")
    else:
        bad = [c for c in w["checks"] if c["conclusion"] not in ("SUCCESS", "SKIPPED", "NEUTRAL", None, "")]
        pend = [c for c in w["checks"] if c["status"] not in ("COMPLETED", None) or (c["status"] == "COMPLETED" and c["conclusion"] in (None, ""))]
        print(f"  W12: {w['repo']}#{w['number']} state={w['state']} m={w['mergeable']} rd={w['reviewDecision']} total={len(w['checks'])} fail={len(bad)} pend={len(pend)}")
        for c in bad:
            print(f"    FAIL: {c['name']} -> {c['status']}/{c['conclusion']}")
        for c in pend:
            print(f"    PEND: {c['name']} -> {c['status']}/{c['conclusion']}")
