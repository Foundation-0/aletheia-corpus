#!/usr/bin/env python3
"""Deep-dive fetcher: PR details + file patches for selected atlas-lean PRs,
plus public repo lists for standout contributors (SOP-10). Read-only."""
import json
import subprocess
import sys
import time
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean")
DD = OUT / "deep_dive"
DD.mkdir(exist_ok=True)
REPO = "repos/facebookresearch/atlas-lean"

PR_NUMBERS = [
    58361, 58493, 58449, 55277, 54164, 52257, 50053, 40921,
    31320, 51014, 42391, 44354, 44629, 50503, 48362, 58011,
    43948, 58367, 57768, 52240,
]

AUTHORS = [
    "akiezun", "CharlesArnal", "neelsomani", "zibo-yang",
    "Paul-Antoine-Bonin", "toskua", "Deicyde", "Anuj-meta",
    "VivienCabannes", "dremauxa", "nambeethoven", "raidwaleed",
    "SonnyDev", "rmunos", "ilabiad",
]


def gh(endpoint):
    for _ in range(4):
        r = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True)
        if r.returncode == 0:
            return json.loads(r.stdout)
        err = r.stderr.strip()
        if "rate limit" in err.lower():
            time.sleep(60)
            continue
        sys.stderr.write(f"ERR {endpoint}: {err[:150]}\n")
        return None
    return None


def main():
    index = []
    for n in PR_NUMBERS:
        pr = gh(f"{REPO}/pulls/{n}")
        if pr is None:
            continue
        files = gh(f"{REPO}/pulls/{n}/files?per_page=100") or []
        rec = {
            "number": n,
            "title": pr["title"],
            "user": pr["user"]["login"],
            "state": pr["state"],
            "draft": pr.get("draft"),
            "created_at": pr["created_at"],
            "merged_at": pr.get("merged_at"),
            "body": (pr.get("body") or "")[:3000],
            "additions": pr.get("additions"),
            "deletions": pr.get("deletions"),
            "changed_files": pr.get("changed_files"),
            "head": pr["head"]["ref"],
            "files": [
                {
                    "filename": f["filename"],
                    "status": f["status"],
                    "additions": f["additions"],
                    "deletions": f["deletions"],
                    "patch": (f.get("patch") or "")[:6000],
                }
                for f in files
            ],
        }
        with open(DD / f"pr_{n}.json", "w") as f:
            json.dump(rec, f, indent=1)
        index.append({"number": n, "title": pr["title"], "files": len(files),
                      "additions": pr.get("additions"), "state": pr["state"]})
        sys.stderr.write(f"pr {n}: {len(files)} files\n")

    authors = {}
    for a in AUTHORS:
        repos = gh(f"users/{a}/repos?per_page=100&sort=updated") or []
        authors[a] = [
            {"full_name": r["full_name"], "description": (r.get("description") or "")[:120],
             "updated_at": r["updated_at"], "stars": r["stargazers_count"], "language": r.get("language")}
            for r in repos if not r.get("fork")
        ]
        sys.stderr.write(f"author {a}: {len(authors[a])} repos\n")
    with open(OUT / "author_graph.json", "w") as f:
        json.dump(authors, f, indent=1)
    with open(DD / "index.json", "w") as f:
        json.dump(index, f, indent=1)
    sys.stderr.write("DONE\n")


main()
