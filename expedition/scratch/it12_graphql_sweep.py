#!/usr/bin/env python3
"""Fast GraphQL sweep of Foundation-0 open/recently-merged PRs + Wave-13/LPI-59 PRs."""
import json
import subprocess
import sys

SINCE_ISO = "2026-12-13T12:58:00Z"
SINCE_DAY_ISO = "2026-12-13T05:30:00Z"

def gh_graphql(query, variables=None):
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in (variables or {}).items():
        if v is None:
            continue
        if isinstance(v, int):
            cmd += ["-F", f"{k}={v}"]
        else:
            cmd += ["-f", f"{k}={v}"]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"gh graphql failed: {p.stderr[:500]}")
    return json.loads(p.stdout)

# 1. Fetch all Foundation-0 repositories
ORG_REPOS_Q = """
query($org: String!, $cursor: String) {
  organization(login: $org) {
    repositories(first: 100, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes {
        name
        isArchived
        openPrs: pullRequests(states: OPEN) { totalCount }
      }
    }
  }
}
"""

OPEN_PRS_Q = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(first: 50, states: OPEN, after: $cursor, orderBy: {field: UPDATED_AT, direction: DESC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        title
        state
        isDraft
        createdAt
        updatedAt
        headRefName
        baseRefName
        mergeable
        mergeStateStatus
        reviewDecision
        author { login }
        latestReviews(first: 20) {
          nodes { author { login } state submittedAt body }
        }
        reviews(last: 10) {
          nodes { author { login } state submittedAt body }
        }
        reviewThreads(last: 30) {
          nodes {
            isResolved
            isOutdated
            path
            line
            comments(last: 3) {
              nodes { author { login } createdAt body }
            }
          }
        }
        comments(last: 10) {
          nodes { author { login } createdAt body }
        }
        commits(last: 1) {
          nodes {
            commit {
              oid
              statusCheckRollup {
                state
                contexts(first: 50) {
                  nodes {
                    __typename
                    ... on CheckRun { name status conclusion }
                    ... on StatusContext { context state }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}
"""

MERGED_PRS_Q = """
query($owner: String!, $name: String!) {
  repository(owner: $owner, name: $name) {
    pullRequests(first: 30, states: MERGED, orderBy: {field: UPDATED_AT, direction: DESC}) {
      nodes {
        number
        title
        mergedAt
        createdAt
        author { login }
        mergedBy { login }
      }
    }
  }
}
"""

SINGLE_PR_Q = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) {
      number
      title
      state
      isDraft
      createdAt
      updatedAt
      mergedAt
      mergedBy { login }
      headRefName
      baseRefName
      mergeable
      mergeStateStatus
      reviewDecision
      author { login }
      latestReviews(first: 20) {
        nodes { author { login } state submittedAt body }
      }
      reviews(last: 10) {
        nodes { author { login } state submittedAt body }
      }
      reviewThreads(last: 30) {
        nodes {
          isResolved
          isOutdated
          path
          line
          comments(last: 3) {
            nodes { author { login } createdAt body }
          }
        }
      }
      comments(last: 10) {
        nodes { author { login } createdAt body }
      }
      commits(last: 1) {
        nodes {
          commit {
            oid
            statusCheckRollup {
              state
              contexts(first: 50) {
                nodes {
                  __typename
                  ... on CheckRun { name status conclusion }
                  ... on StatusContext { context state }
                }
              }
            }
          }
        }
      }
    }
  }
}
"""

def parse_checks(pr):
    commits = (pr.get("commits") or {}).get("nodes") or []
    if not commits:
        return {}, [], [], None
    c = commits[0].get("commit") or {}
    sha = (c.get("oid") or "")[:7]
    rollup = c.get("statusCheckRollup") or {}
    nodes = ((rollup.get("contexts") or {}).get("nodes")) or []
    counts = {}
    bad = []
    pend = []
    for n in nodes:
        if n.get("__typename") == "CheckRun":
            name = n.get("name") or "?"
            st = n.get("conclusion") or n.get("status") or "UNK"
        else:
            name = n.get("context") or "?"
            st = n.get("state") or "UNK"
        counts[st] = counts.get(st, 0) + 1
        if st in ("FAILURE", "ERROR", "TIMED_OUT", "ACTION_REQUIRED", "CANCELLED", "STARTUP_FAILURE"):
            bad.append(f"{name}:{st}")
        elif st in ("PENDING", "QUEUED", "IN_PROGRESS", "EXPECTED", "WAITING"):
            pend.append(f"{name}:{st}")
    return counts, bad, pend, sha

def main():
    # Fetch F0 repos
    repos = []
    cursor = None
    while True:
        res = gh_graphql(ORG_REPOS_Q, {"org": "Foundation-0", "cursor": cursor})
        r = res["data"]["organization"]["repositories"]
        repos.extend(r["nodes"])
        if not r["pageInfo"]["hasNextPage"]:
            break
        cursor = r["pageInfo"]["endCursor"]

    active_repos = [r for r in repos if not r["isArchived"]]
    print(f"Foundation-0 active repos: {len(active_repos)}")

    open_prs = []
    merged_since_it11 = []
    merged_since_0530 = []
    opened_since_it11 = []

    for r in active_repos:
        rname = r["name"]
        # Open PRs
        if r["openPrs"]["totalCount"] > 0:
            cursor = None
            while True:
                res = gh_graphql(OPEN_PRS_Q, {"owner": "Foundation-0", "name": rname, "cursor": cursor})
                prs = res["data"]["repository"]["pullRequests"]
                for pr in prs["nodes"]:
                    pr["repo"] = f"Foundation-0/{rname}"
                    open_prs.append(pr)
                    if (pr.get("createdAt") or "") >= SINCE_ISO:
                        opened_since_it11.append(pr)
                if not prs["pageInfo"]["hasNextPage"]:
                    break
                cursor = prs["pageInfo"]["endCursor"]
        # Merged PRs
        res = gh_graphql(MERGED_PRS_Q, {"owner": "Foundation-0", "name": rname})
        for m in res["data"]["repository"]["pullRequests"]["nodes"]:
            m["repo"] = f"Foundation-0/{rname}"
            ma = m.get("mergedAt") or ""
            if ma >= SINCE_ISO:
                merged_since_it11.append(m)
            if ma >= SINCE_DAY_ISO:
                merged_since_0530.append(m)

    # Also check watched PRs across orgs & It11 5 incentre-lattices PRs
    watched = [
        ("Foundation-0", "incentre-lattices", 55),
        ("Foundation-0", "incentre-lattices", 57),
        ("Foundation-0", "incentre-lattices", 58),
        ("Foundation-0", "incentre-lattices", 51),
        ("Foundation-0", "incentre-lattices", 43),
        ("Foundation-0", "incentre-lattices", 54),
        ("Foundation-0", "bi0", 4),
        ("Foundation-0", "bayt-al-hikma", 33),
        ("Foundation-0", "math0", 102),
        ("aska-physical", "optifab", 37),
        ("Moissanite-Labs", "hone", 19),
        ("Moissanite-Labs", "transverse-interp", 13),
        ("Moissanite-Labs", "siliquant", 161),
        ("Moissanite-Labs", "siliquant", 162),
        ("Moissanite-Labs", "siliquant", 163),
        ("Moissanite-Labs", "siliquant", 164),
        ("Foundation-0", "f0", 86),
        ("Foundation-0", "aletheia-corpus", 5),
        # Also check It11 prior watched
        ("Foundation-0", "silic0n", 8),
        ("Foundation-0", "math0", 100),
        ("Foundation-0", "math0", 101),
        ("Foundation-0", "gravity", 37),
        ("Foundation-0", "spectral-inertia", 7),
        ("Foundation-0", "ground0", 47),
        ("Foundation-0", "continuum", 54),
        ("Foundation-0", "continuum", 34),
    ]
    watched_data = []
    for owner, name, num in watched:
        res = gh_graphql(SINGLE_PR_Q, {"owner": owner, "name": name, "number": num})
        pr = res["data"]["repository"]["pullRequest"]
        pr["repo"] = f"{owner}/{name}"
        watched_data.append(pr)

    # Also check recently merged in Moissanite-Labs / aska-physical watched repos
    other_merged = []
    for owner, name in [("aska-physical", "optifab"), ("Moissanite-Labs", "hone"), ("Moissanite-Labs", "transverse-interp"), ("Moissanite-Labs", "siliquant")]:
        res = gh_graphql(MERGED_PRS_Q, {"owner": owner, "name": name})
        for m in res["data"]["repository"]["pullRequests"]["nodes"]:
            if (m.get("mergedAt") or "") >= SINCE_ISO:
                m["repo"] = f"{owner}/{name}"
                other_merged.append(m)

    out = {
        "open_f0_count": len(open_prs),
        "merged_f0_since_it11": merged_since_it11,
        "merged_f0_since_0530_count": len(merged_since_0530),
        "opened_f0_since_it11": [
            {"repo": p["repo"], "number": p["number"], "author": (p.get("author") or {}).get("login"), "createdAt": p["createdAt"], "title": p["title"]}
            for p in opened_since_it11
        ],
        "other_merged_since_it11": other_merged,
        "open_f0_prs": open_prs,
        "watched_prs": watched_data,
    }
    with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it12_raw.json", "w") as f:
        json.dump(out, f, indent=2)

    print(f"OPEN F0 PRs: {len(open_prs)}")
    print(f"MERGED F0 since 12:58Z ({len(merged_since_it11)}):")
    for m in sorted(merged_since_it11, key=lambda x: x["mergedAt"]):
        print(f"  {m['repo']}#{m['number']} by={(m.get('author') or {}).get('login')} mergedBy={(m.get('mergedBy') or {}).get('login')} at={m['mergedAt']} :: {m['title'][:70]}")
    print(f"MERGED F0 since 05:30Z: {len(merged_since_0530)}")
    print(f"OPENED F0 since 12:58Z ({len(opened_since_it11)}):")
    for p in opened_since_it11:
        print(f"  {p['repo']}#{p['number']} by={(p.get('author') or {}).get('login')} at={p['createdAt']} :: {p['title'][:70]}")
    print(f"OTHER MERGED since 12:58Z: {len(other_merged)}")

    print("\n=== WATCHED & IT11 PRs ===")
    for pr in watched_data:
        counts, bad, pend, sha = parse_checks(pr)
        au = (pr.get("author") or {}).get("login")
        revs = [(r.get("author", {}).get("login"), r.get("state"), r.get("submittedAt")) for r in (pr.get("reviews") or {}).get("nodes") or [] if (r.get("submittedAt") or "") >= SINCE_ISO]
        unres = [t for t in (pr.get("reviewThreads") or {}).get("nodes") or [] if not t.get("isResolved") and not t.get("isOutdated")]
        cmts = [(c.get("author", {}).get("login"), c.get("createdAt")) for c in (pr.get("comments") or {}).get("nodes") or [] if (c.get("createdAt") or "") >= SINCE_ISO]
        print(f"  {pr['repo']}#{pr['number']} [{au}/{pr['headRefName']}] {sha} st={pr['state']} m={pr['mergeable']}/{pr['mergeStateStatus']} rd={pr['reviewDecision']} chk={counts} bad={bad} pend={pend} newRevs={revs} unresThreads={len(unres)} newCmts={len(cmts)}")

    print("\n=== ANOMALIES ACROSS ALL OPEN F0 PRs ===")
    anoms = []
    for pr in open_prs:
        counts, bad, pend, sha = parse_checks(pr)
        au = (pr.get("author") or {}).get("login")
        revs_new = [(r.get("author", {}).get("login"), r.get("state"), r.get("submittedAt")) for r in (pr.get("reviews") or {}).get("nodes") or [] if (r.get("submittedAt") or "") >= SINCE_ISO]
        cmts_new = [(c.get("author", {}).get("login"), c.get("createdAt")) for c in (pr.get("comments") or {}).get("nodes") or [] if (c.get("createdAt") or "") >= SINCE_ISO]
        unres = [t for t in (pr.get("reviewThreads") or {}).get("nodes") or [] if not t.get("isResolved") and not t.get("isOutdated")]
        flags = []
        if pr["mergeable"] == "CONFLICTING" or pr["mergeStateStatus"] == "DIRTY":
            flags.append("CONFLICT")
        if pr["reviewDecision"] == "CHANGES_REQUESTED":
            flags.append("CHANGES_REQ")
        if bad:
            flags.append(f"BAD_CI({','.join(bad[:3])})")
        if pend:
            flags.append(f"PEND_CI({len(pend)})")
        if revs_new:
            flags.append(f"NEW_REV({revs_new})")
        if cmts_new:
            flags.append(f"NEW_CMT({len(cmts_new)})")
        if unres and au == "ahrazzle":
            flags.append(f"UNRES_THREADS({len(unres)})")
        if flags:
            anoms.append((pr["repo"], pr["number"], au, pr["headRefName"], sha, pr["mergeable"], pr["reviewDecision"], flags))
    for repo, num, au, head, sha, m, rd, flags in sorted(anoms):
        print(f"  {repo}#{num} [{au}/{head}] {sha} m={m} rd={rd} :: {' | '.join(flags)}")

if __name__ == "__main__":
    main()
