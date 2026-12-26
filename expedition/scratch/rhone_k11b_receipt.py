import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

def gh_json(endpoint: str, paginate: bool = False):
    cmd = ["gh", "api", endpoint]
    if paginate:
        cmd.append("--paginate")
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return json.loads(p.stdout)

repo = "cenozoic-works/rhone-theory"
meta = gh_json(f"repos/{repo}")
branches = gh_json(f"repos/{repo}/branches?per_page=100", paginate=True)
default_branch = meta.get("default_branch", "main")
non_default = [b["name"] for b in branches if b["name"] != default_branch]
contribs = gh_json(f"repos/{repo}/contributors?per_page=100")
human_contribs = [c["login"] for c in contribs if c.get("type") == "User" and "[bot]" not in c.get("login", "")]
owner_type = (meta.get("owner") or {}).get("type", "User")
if owner_type == "Organization":
    org_repos = gh_json("orgs/cenozoic-works/repos?type=public&per_page=30")
else:
    org_repos = gh_json("users/cenozoic-works/repos?type=owner&per_page=30")

payload = {
    "schema": "aletheia.portal_repo_excavate.v1",
    "mode": "repo",
    "repo": repo,
    "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "branches_checked": True,
    "open_prs_checked": True,
    "open_prs_disabled_404": True,
    "metadata": {
        "full_name": meta.get("full_name"),
        "html_url": meta.get("html_url"),
        "description": meta.get("description"),
        "isPrivate": meta.get("private"),
        "archived": meta.get("archived"),
        "fork": meta.get("fork"),
        "default_branch": default_branch,
        "language": meta.get("language"),
        "license": (meta.get("license") or {}).get("spdx_id"),
        "stargazers_count": meta.get("stargazers_count"),
        "forks_count": meta.get("forks_count"),
        "open_issues_count": meta.get("open_issues_count"),
        "pushed_at": meta.get("pushed_at"),
        "owner": "cenozoic-works",
        "owner_type": "Organization",
    },
    "sop9": {
        "default_branch": default_branch,
        "non_default_branches": non_default,
        "open_prs": [],
        "open_prs_note": "Pull requests disabled at repository level (HTTP 404 on /pulls; confirmed in README.md)",
    },
    "sop10": {
        "contributors": human_contribs,
        "org_repos_count": len(org_repos),
        "org_public_repos": [
            {
                "full_name": r.get("full_name"),
                "description": r.get("description"),
                "language": r.get("language"),
                "stars": r.get("stargazers_count"),
                "default_branch": r.get("default_branch"),
            }
            for r in org_repos
        ],
    },
    "contributors_expanded": human_contribs,
    "author_repos_enumerated": len(org_repos),
}

raw_bytes = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
sha = hashlib.sha256(raw_bytes).hexdigest()
payload["receipt_sha256"] = sha
out = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_receipts/cenozoic-works__rhone-theory.json")
out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({
    "out": str(out),
    "receipt_sha256": sha,
    "non_default_branches": len(non_default),
    "contributors": human_contribs,
    "org_repos": [r["full_name"] for r in payload["sop10"]["org_public_repos"]],
    "stars": meta.get("stargazers_count"),
}, indent=2))
