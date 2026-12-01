#!/usr/bin/env python3
"""Fetch concise factual topology of Foundation-0 public repos via gh api (read-only)."""
import base64
import json
import os
import subprocess
import sys
from pathlib import Path

REPOS = [
    "cave-expedition",
    "continuum",
    "f0",
    "aletheion",
    "physics0",
    "gravity",
    "st0a",
    "bayt-al-hikma",
    "math0",
    "quotient-lp-bounds",
    "incentre-lattices",
    "fractals",
    "point-charges",
    "covering-min-modulus",
    "rigid-realizations",
    "gfq-codes",
    "certified-orbits",
    "relative-equilibria",
    "aletheia",
    "formal-claims-audit",
]

def gh_json(endpoint: str):
    res = subprocess.run(
        ["gh", "api", endpoint],
        capture_output=True,
        text=True,
        timeout=20,
    )
    if res.returncode != 0:
        return None
    try:
        return json.loads(res.stdout)
    except Exception:
        return None

def main() -> int:
    out_lines = [
        "# Foundation-0 Live Public Repository Topology (Read-Only Snapshot)",
        "",
        "| Repo | Head | Desc | Top-Level Entries | Open PRs |",
        "|---|---|---|---|---|",
    ]
    details = []
    for repo in REPOS:
        meta = gh_json(f"repos/Foundation-0/{repo}")
        if not meta or meta.get("private") is not False:
            out_lines.append(f"| `{repo}` | SKIP | private-or-missing | - | - |")
            continue
        branch = meta.get("default_branch", "main")
        commit = gh_json(f"repos/Foundation-0/{repo}/commits/{branch}")
        sha = (commit.get("sha") or "?")[:8] if isinstance(commit, dict) else "?"
        desc = (meta.get("description") or "").replace("|", "/").strip()[:120]
        contents = gh_json(f"repos/Foundation-0/{repo}/contents")
        entries = []
        if isinstance(contents, list):
            entries = [c.get("name", "") for c in contents[:14]]
        prs = gh_json(f"repos/Foundation-0/{repo}/pulls?state=open&per_page=10")
        pr_str = ", ".join(f"#{p['number']}" for p in prs) if isinstance(prs, list) and prs else "0"
        out_lines.append(
            f"| `{repo}` | `{sha}` | {desc} | `{', '.join(entries)}` | {pr_str} |"
        )
        # Fetch README snippet (first 35 non-empty lines) for core repos
        readme = gh_json(f"repos/Foundation-0/{repo}/readme")
        snippet = []
        if isinstance(readme, dict) and readme.get("content"):
            try:
                raw = base64.b64decode(readme["content"]).decode("utf-8", errors="replace")
                for ln in raw.splitlines():
                    s = ln.rstrip()
                    if s:
                        snippet.append(s[:160])
                    if len(snippet) >= 24:
                        break
            except Exception:
                pass
        # Fetch open issues (breakthrough trackers)
        issues = gh_json(f"repos/Foundation-0/{repo}/issues?state=open&per_page=5")
        issue_titles = []
        if isinstance(issues, list):
            for it in issues:
                if "pull_request" not in it:
                    issue_titles.append(f"#{it['number']}: {it.get('title','')[:90]}")
        details.append(f"\n## Foundation-0/{repo} (`{sha}`)\n")
        if desc:
            details.append(f"**Description:** {desc}\n")
        if issue_titles:
            details.append("**Open Issues:** " + " ; ".join(issue_titles) + "\n")
        if snippet:
            details.append("```markdown\n" + "\n".join(snippet) + "\n```\n")

    out_path = Path(os.environ["HOME"]) / "Projects/expedition/scratch/DOSSIER_C_F0_REPO_TOPOLOGY.md"
    out_path.write_text("\n".join(out_lines) + "\n\n---\n" + "".join(details), encoding="utf-8")
    print(f"Wrote {out_path} ({len(out_lines)} summary rows, {out_path.stat().st_size} bytes)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
