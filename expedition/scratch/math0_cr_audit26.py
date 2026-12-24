#!/usr/bin/env python3
"""Pass 1: audit 26 CHANGES_REQUESTED PRs in Foundation-0/math0."""
import json, subprocess, sys
from datetime import datetime, timezone

PRS = [276,275,273,272,268,241,238,237,236,235,224,220,217,210,209,208,207,206,205,204,203,202,201,198,192,98]
REPO = "Foundation-0/math0"

def api(endpoint):
    r = subprocess.run(["gh","api",endpoint,"--paginate"],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return {"__error__": r.stderr.strip()}
    try:
        return json.loads(r.stdout)
    except json.JSONDecodeError:
        # paginated: multiple JSON arrays concatenated
        out, dec = [], json.JSONDecoder()
        s = r.stdout; idx = 0
        while idx < len(s):
            while idx < len(s) and s[idx] in " \n\t": idx += 1
            if idx >= len(s): break
            obj, end = dec.raw_decode(s, idx)
            out.append(obj); idx = end
        if len(out) == 1: return out[0]
        # flatten lists
        flat = []
        for o in out:
            if isinstance(o, list): flat.extend(o)
            else: flat.append(o)
        return flat

def parse_dt(s):
    return datetime.fromisoformat(s.replace("Z","+00:00"))

results = []
for n in PRS:
    pr = api(f"repos/{REPO}/pulls/{n}")
    if isinstance(pr, dict) and "__error__" in pr:
        results.append({"number": n, "error": pr["__error__"]}); continue
    head_sha = pr["head"]["sha"]
    # reviews
    reviews = api(f"repos/{REPO}/pulls/{n}/reviews")
    if isinstance(reviews, dict): reviews = []
    cr_reviews = [r for r in reviews if r.get("state") == "CHANGES_REQUESTED"]
    latest_cr = max(cr_reviews, key=lambda r: parse_dt(r["submitted_at"])) if cr_reviews else None
    # issue comments
    comments = api(f"repos/{REPO}/issues/{n}/comments")
    if isinstance(comments, dict): comments = []
    # review comments (inline)
    rcomments = api(f"repos/{REPO}/pulls/{n}/comments")
    if isinstance(rcomments, dict): rcomments = []
    # commits
    commits = api(f"repos/{REPO}/pulls/{n}/commits")
    if isinstance(commits, dict): commits = []
    # review requests
    rr = pr.get("requested_reviewers", [])
    review_requests = [u["login"] for u in rr]

    entry = {
        "number": n,
        "title": pr["title"],
        "head_sha": head_sha,
        "branch": pr["head"]["ref"],
        "review_requests": review_requests,
    }
    if latest_cr:
        cr_sha = latest_cr.get("commit_id","")
        cr_sub = parse_dt(latest_cr["submitted_at"])
        entry["cr"] = {
            "commit_id": cr_sha,
            "submitted_at": latest_cr["submitted_at"],
            "user": latest_cr["user"]["login"],
            "body": latest_cr.get("body",""),
        }
        # commits after cr_sha: find index of cr_sha in commits list
        msgs = [c["commit"]["message"] for c in commits]
        shas = [c["sha"] for c in commits]
        after = []
        if cr_sha in shas:
            i = shas.index(cr_sha)
            after = commits[i+1:]
        else:
            # cr_sha may not be in list (e.g. short); try prefix match
            after = [c for c in commits if not any(c["sha"].startswith(s) or s.startswith(c["sha"][:7]) for s in [cr_sha])]
        entry["commits_after_cr"] = [
            {"sha": c["sha"][:10], "message": c["commit"]["message"].splitlines()[0]}
            for c in after
        ]
        # comments after cr submitted_at
        after_comments = []
        for c in comments:
            if parse_dt(c["created_at"]) > cr_sub:
                after_comments.append({
                    "user": c["user"]["login"],
                    "created_at": c["created_at"],
                    "body": c["body"][:2000],
                })
        for c in rcomments:
            if parse_dt(c["created_at"]) > cr_sub:
                after_comments.append({
                    "user": c["user"]["login"],
                    "created_at": c["created_at"],
                    "body": c["body"][:2000],
                    "inline": True,
                })
        after_comments.sort(key=lambda c: c["created_at"])
        entry["comments_after_cr"] = after_comments
    else:
        entry["cr"] = None
    results.append(entry)

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_cr_audit26_raw.json","w") as f:
    json.dump(results, f, indent=1)

# quick summary
for e in results:
    if "error" in e:
        print(f"#{e['number']} ERROR {e['error']}"); continue
    cr = e.get("cr")
    ncomm = len(e.get("commits_after_cr",[]))
    ncomm_after = len(e.get("comments_after_cr",[]))
    print(f"#{e['number']} cr={'yes' if cr else 'NO'} commits_after={ncomm} comments_after={ncomm_after} rr={e['review_requests']}")
