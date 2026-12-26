#!/usr/bin/env python3
"""Check org-level alerts, teams, members, outside collaborators, and org-wide open PRs/review requests."""

import json
import subprocess
from pathlib import Path

CUTOFF = "2026-12-07T00:00:00Z"
ORGS = ["Foundation-0", "Moissanite-Labs"]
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


def main():
    out = {}
    for org in ORGS:
        info = {}
        endpoints = {
            "dependabot_alerts": f"/orgs/{org}/dependabot/alerts?state=open&per_page=100",
            "code_scanning_alerts": f"/orgs/{org}/code-scanning/alerts?state=open&per_page=100",
            "secret_scanning_alerts": f"/orgs/{org}/secret-scanning/alerts?state=open&per_page=100",
            "outside_collaborators": f"/orgs/{org}/outside_collaborators?per_page=100",
            "members": f"/orgs/{org}/members?per_page=100",
            "teams": f"/orgs/{org}/teams?per_page=100",
        }
        for key, ep in endpoints.items():
            res = gh_api(ep, paginate=True)
            if isinstance(res, list):
                recent = [
                    x for x in res
                    if (x.get("created_at") or "") >= CUTOFF or (x.get("updated_at") or "") >= CUTOFF
                ]
                info[key] = {
                    "count": len(res),
                    "recent_since_cutoff": len(recent),
                    "items": res,
                }
            else:
                info[key] = res
        out[org] = info

    (CACHE / "org_level_checks.json").write_text(json.dumps(out, indent=2))
    for org, info in out.items():
        print(f"=== {org} ===")
        for k, v in info.items():
            if isinstance(v, dict) and "_error" in v:
                print(f"  {k}: ERR {v['_error'][:140]}")
            elif isinstance(v, dict) and "count" in v:
                if k in ("members", "outside_collaborators"):
                    vals = [x.get("login") for x in v["items"]]
                    print(f"  {k} ({v['count']}): {vals}")
                elif k == "teams":
                    vals = [f"{x.get('slug')} ({x.get('privacy')})" for x in v["items"]]
                    print(f"  {k} ({v['count']}): {vals}")
                else:
                    by_repo = {}
                    recent_items = []
                    for x in v["items"]:
                        rn = (x.get("repository") or {}).get("full_name") or "?"
                        by_repo[rn] = by_repo.get(rn, 0) + 1
                        if (x.get("created_at") or "") >= CUTOFF or (x.get("updated_at") or "") >= CUTOFF:
                            recent_items.append((rn, x.get("number"), x.get("created_at"), x.get("secret_type") or (x.get("rule") or {}).get("id") or (x.get("security_advisory") or {}).get("ghsa_id")))
                    print(f"  {k}: open={v['count']} recent={v['recent_since_cutoff']} by_repo={by_repo} recent_details={recent_items[:10]}")


if __name__ == "__main__":
    main()
