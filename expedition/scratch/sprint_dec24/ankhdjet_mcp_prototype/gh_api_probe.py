"""Live GitHub API portal probe for mpai17/ankhdjet (read-only)."""
import json
import urllib.request


def get(url):
    req = urllib.request.Request(
        url, headers={"User-Agent": "hermes-agent", "Accept": "application/vnd.github+json"}
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.load(resp)


base = "https://api.github.com"
repo = get(base + "/repos/mpai17/ankhdjet")
print("REPO:", json.dumps({k: repo.get(k) for k in [
    "full_name", "default_branch", "license", "created_at", "pushed_at", "size",
    "stargazers_count", "fork", "html_url", "description"]}, indent=1))
print("OWNER:", json.dumps({k: repo["owner"].get(k) for k in [
    "login", "type", "public_repos", "followers", "html_url"]}, indent=1))
print("BRANCHES:", [b["name"] for b in get(base + "/repos/mpai17/ankhdjet/branches?per_page=100")])
print("PRS:", [(p["number"], p["state"], p["title"])
               for p in get(base + "/repos/mpai17/ankhdjet/pulls?state=all&per_page=100")])
print("TAGS:", [t["name"] for t in get(base + "/repos/mpai17/ankhdjet/tags?per_page=100")])
print("COMMITS:", [(c["sha"][:12], c["commit"]["message"].splitlines()[0])
                   for c in get(base + "/repos/mpai17/ankhdjet/commits?per_page=30")])
repos = get(base + "/users/mpai17/repos?per_page=100&sort=updated")
print("ALL PUBLIC REPOS:", len(repos))
for r in repos:
    print("  REPO:", r["name"], "fork=", r["fork"], "created=", r["created_at"][:10],
          "pushed=", r["pushed_at"][:10], "lang=", r["language"],
          "lic=", r["license"]["spdx_id"] if r["license"] else None,
          "desc=", r["description"])
