#!/usr/bin/env python3
"""Fast GraphQL sweep (It13) of Foundation-0 open/recently-merged PRs + Wave-13/14 & LPI-59 PRs."""
import json
import os
import subprocess
import sys

SINCE_ISO = "2026-12-13T13:45:00Z"
SINCE_IT12_END = "2026-12-13T14:02:00Z"
SINCE_DAY_ISO = "2026-12-13T05:30:00Z"
IT12_RAW_PATH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it12_raw.json"
IT13_RAW_PATH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/f0_sweep_it13_raw.json"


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
    data = json.loads(p.stdout)
    if data.get("errors"):
        raise RuntimeError(f"gh graphql errors: {str(data['errors'])[:500]}")
    return data


ORG_REPOS_Q = """
query($org: String!, $cursor: String) {
  organization(login: $org) {
    repositories(first: 100, after: $cursor) {
      pageInfo { hasNextPage endCursor }
      nodes {
        name
        isArchived
        pushedAt
        updatedAt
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
        reviews(last: 15) {
          nodes { author { login } state submittedAt body }
        }
        reviewThreads(last: 40) {
          nodes {
            isResolved
            isOutdated
            path
            line
            comments(last: 5) {
              nodes { author { login } createdAt body }
            }
          }
        }
        comments(last: 15) {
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
    pullRequests(first: 50, states: MERGED, orderBy: {field: UPDATED_AT, direction: DESC}) {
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

CLOSED_PRS_Q = """
query($owner: String!, $name: String!) {
  repository(owner: $owner, name: $name) {
    pullRequests(first: 20, states: CLOSED, orderBy: {field: UPDATED_AT, direction: DESC}) {
      nodes {
        number
        title
        closedAt
        author { login }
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
      closedAt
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
      reviews(last: 15) {
        nodes { author { login } state submittedAt body }
      }
      reviewThreads(last: 40) {
        nodes {
          isResolved
          isOutdated
          path
          line
          comments(last: 5) {
            nodes { author { login } createdAt body }
          }
        }
      }
      comments(last: 15) {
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
    it12 = {}
    if os.path.exists(IT12_RAW_PATH):
        with open(IT12_RAW_PATH) as f:
            it12 = json.load(f)
    it12_open_keys = {f"{p['repo']}#{p['number']}" for p in it12.get("open_f0_prs", [])}
    it12_merged_keys = {f"{m['repo']}#{m['number']}" for m in it12.get("merged_f0_since_it11", [])}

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
    merged_since_it12 = []
    merged_since_0530 = []
    closed_since_it12 = []
    opened_since_it12 = []

    for r in active_repos:
        rname = r["name"]
        if r["openPrs"]["totalCount"] > 0:
            cursor = None
            while True:
                res = gh_graphql(OPEN_PRS_Q, {"owner": "Foundation-0", "name": rname, "cursor": cursor})
                prs = res["data"]["repository"]["pullRequests"]
                for pr in prs["nodes"]:
                    pr["repo"] = f"Foundation-0/{rname}"
                    open_prs.append(pr)
                    key = f"{pr['repo']}#{pr['number']}"
                    if (pr.get("createdAt") or "") >= SINCE_ISO or (it12_open_keys and key not in it12_open_keys):
                        opened_since_it12.append(pr)
                if not prs["pageInfo"]["hasNextPage"]:
                    break
                cursor = prs["pageInfo"]["endCursor"]

        pushed = r.get("pushedAt") or ""
        updated = r.get("updatedAt") or ""
        if pushed >= "2026-12-13T05:00:00Z" or updated >= "2026-12-13T05:00:00Z":
            res = gh_graphql(MERGED_PRS_Q, {"owner": "Foundation-0", "name": rname})
            for m in res["data"]["repository"]["pullRequests"]["nodes"]:
                m["repo"] = f"Foundation-0/{rname}"
                ma = m.get("mergedAt") or ""
                key = f"{m['repo']}#{m['number']}"
                if ma >= SINCE_DAY_ISO:
                    merged_since_0530.append(m)
                if ma >= SINCE_ISO and key not in it12_merged_keys:
                    merged_since_it12.append(m)
            if pushed >= "2026-12-13T13:30:00Z" or updated >= "2026-12-13T13:30:00Z":
                cres = gh_graphql(CLOSED_PRS_Q, {"owner": "Foundation-0", "name": rname})
                for c in cres["data"]["repository"]["pullRequests"]["nodes"]:
                    c["repo"] = f"Foundation-0/{rname}"
                    ca = c.get("closedAt") or ""
                    if ca >= SINCE_ISO:
                        closed_since_it12.append(c)

    watched = [
        ("Foundation-0", "incentre-lattices", 51),
        ("Foundation-0", "incentre-lattices", 43),
        ("Foundation-0", "bi0", 4),
        ("Foundation-0", "rigid-realizations", 27),
        ("Foundation-0", "math0", 103),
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
        # Prior watched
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
        if pr is None:
            print(f"WARNING: {owner}/{name}#{num} not found!")
            continue
        pr["repo"] = f"{owner}/{name}"
        watched_data.append(pr)

    # Also check recently merged & open in other watched repos
    other_merged = []
    other_open_new = []
    for owner, name in [
        ("aska-physical", "optifab"),
        ("Moissanite-Labs", "hone"),
        ("Moissanite-Labs", "transverse-interp"),
        ("Moissanite-Labs", "siliquant"),
    ]:
        res = gh_graphql(MERGED_PRS_Q, {"owner": owner, "name": name})
        for m in res["data"]["repository"]["pullRequests"]["nodes"]:
            if (m.get("mergedAt") or "") >= SINCE_ISO:
                m["repo"] = f"{owner}/{name}"
                other_merged.append(m)
        ores = gh_graphql(OPEN_PRS_Q, {"owner": owner, "name": name, "cursor": None})
        for p in ores["data"]["repository"]["pullRequests"]["nodes"]:
            if (p.get("createdAt") or "") >= SINCE_ISO:
                p["repo"] = f"{owner}/{name}"
                other_open_new.append(p)

    # Check PRs that disappeared from open_f0_prs since It12
    now_open_keys = {f"{p['repo']}#{p['number']}" for p in open_prs}
    disappeared = sorted(it12_open_keys - now_open_keys)

    out = {
        "open_f0_count": len(open_prs),
        "merged_f0_since_it12": merged_since_it12,
        "merged_f0_since_0530_count": len(merged_since_0530),
        "closed_f0_since_it12": closed_since_it12,
        "opened_f0_since_it12": [
            {
                "repo": p["repo"],
                "number": p["number"],
                "author": (p.get("author") or {}).get("login"),
                "createdAt": p["createdAt"],
                "title": p["title"],
            }
            for p in opened_since_it12
        ],
        "disappeared_from_open_since_it12": disappeared,
        "other_merged_since_it12": other_merged,
        "other_open_new_since_it12": [
            {
                "repo": p["repo"],
                "number": p["number"],
                "author": (p.get("author") or {}).get("login"),
                "createdAt": p["createdAt"],
                "title": p["title"],
            }
            for p in other_open_new
        ],
        "open_f0_prs": open_prs,
        "watched_prs": watched_data,
    }
    with open(IT13_RAW_PATH, "w") as f:
        json.dump(out, f, indent=2)

    print(f"OPEN F0 PRs: {len(open_prs)} (It12 was {len(it12_open_keys)})")
    print(f"DISAPPEARED FROM OPEN since It12 ({len(disappeared)}): {disappeared}")
    print(f"MERGED F0 since It12 ({len(merged_since_it12)}):")
    for m in sorted(merged_since_it12, key=lambda x: x["mergedAt"]):
        print(
            f"  {m['repo']}#{m['number']} by={(m.get('author') or {}).get('login')} "
            f"mergedBy={(m.get('mergedBy') or {}).get('login')} at={m['mergedAt']} :: {m['title'][:70]}"
        )
    print(f"MERGED F0 since 05:30Z: {len(merged_since_0530)}")
    print(f"CLOSED (unmerged) F0 since It12 ({len(closed_since_it12)}):")
    for c in closed_since_it12:
        print(f"  {c['repo']}#{c['number']} by={(c.get('author') or {}).get('login')} at={c['closedAt']} :: {c['title'][:70]}")
    print(f"OPENED F0 since It12 ({len(opened_since_it12)}):")
    for p in sorted(opened_since_it12, key=lambda x: x["createdAt"]):
        print(f"  {p['repo']}#{p['number']} by={(p.get('author') or {}).get('login')} at={p['createdAt']} :: {p['title'][:70]}")
    print(f"OTHER MERGED since It12 ({len(other_merged)}):")
    for m in other_merged:
        print(f"  {m['repo']}#{m['number']} by={(m.get('author') or {}).get('login')} at={m['mergedAt']}")
    print(f"OTHER OPENED since It12 ({len(other_open_new)}):")
    for p in other_open_new:
        print(f"  {p['repo']}#{p['number']} by={(p.get('author') or {}).get('login')} at={p['createdAt']} :: {p['title'][:70]}")

    print("\n=== WATCHED & WAVE-13/14 / LPI-59 PRs ===")
    for pr in watched_data:
        counts, bad, pend, sha = parse_checks(pr)
        au = (pr.get("author") or {}).get("login")
        revs = [
            ((r.get("author") or {}).get("login"), r.get("state"), r.get("submittedAt"))
            for r in (pr.get("reviews") or {}).get("nodes") or []
            if (r.get("submittedAt") or "") >= SINCE_ISO
        ]
        unres = [
            t for t in (pr.get("reviewThreads") or {}).get("nodes") or []
            if not t.get("isResolved") and not t.get("isOutdated")
        ]
        cmts = [
            ((c.get("author") or {}).get("login"), c.get("createdAt"))
            for c in (pr.get("comments") or {}).get("nodes") or []
            if (c.get("createdAt") or "") >= SINCE_ISO
        ]
        print(
            f"  {pr['repo']}#{pr['number']} [{au}/{pr['headRefName']}] {sha} st={pr['state']} "
            f"m={pr['mergeable']}/{pr['mergeStateStatus']} rd={pr['reviewDecision']} "
            f"chk={counts} bad={bad} pend={pend} newRevs={revs} unres={len(unres)} newCmts={len(cmts)}"
        )

    print("\n=== ANOMALIES ACROSS ALL OPEN F0 PRs ===")
    anoms = []
    for pr in open_prs:
        counts, bad, pend, sha = parse_checks(pr)
        au = (pr.get("author") or {}).get("login")
        revs_new = [
            ((r.get("author") or {}).get("login"), r.get("state"), r.get("submittedAt"))
            for r in (pr.get("reviews") or {}).get("nodes") or []
            if (r.get("submittedAt") or "") >= SINCE_ISO
        ]
        cmts_new = [
            ((c.get("author") or {}).get("login"), c.get("createdAt"))
            for c in (pr.get("comments") or {}).get("nodes") or []
            if (c.get("createdAt") or "") >= SINCE_ISO
        ]
        unres = [
            t for t in (pr.get("reviewThreads") or {}).get("nodes") or []
            if not t.get("isResolved") and not t.get("isOutdated")
        ]
        flags = []
        if pr["mergeable"] in ("CONFLICTING", "UNKNOWN") or pr["mergeStateStatus"] == "DIRTY":
            flags.append(f"MERGE({pr['mergeable']}/{pr['mergeStateStatus']})")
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
