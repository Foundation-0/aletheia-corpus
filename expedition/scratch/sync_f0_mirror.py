#!/usr/bin/env python3
"""Sync read-only shallow mirror of core Foundation-0 Continuum repos + list open PRs."""
import json
import os
import subprocess
import sys
from pathlib import Path

MIRROR_REPOS = [
    "cave-expedition",
    "continuum",
    "bayt-al-hikma",
    "gravity",
    "physics0",
    "fractals",
    "incentre-lattices",
    "quotient-lp-bounds",
    "point-charges",
    "math0",
    "formal-claims-audit",
]

def main() -> int:
    root = Path(os.environ["HOME"]) / ".cache/f0-continuum-mirror"
    root.mkdir(parents=True, exist_ok=True)
    status_rows = []
    pr_lines = ["# Foundation-0 Open PRs & Non-Main Branches Snapshot", ""]
    for repo in MIRROR_REPOS:
        dst = root / repo
        if (dst / ".git").is_dir():
            subprocess.run(["git", "-C", str(dst), "fetch", "--depth", "1", "origin", "HEAD"],
                           capture_output=True, text=True, timeout=30)
            subprocess.run(["git", "-C", str(dst), "reset", "--hard", "FETCH_HEAD"],
                           capture_output=True, text=True, timeout=30)
        else:
            subprocess.run(
                ["git", "clone", "--depth", "1", f"https://github.com/Foundation-0/{repo}.git", str(dst)],
                capture_output=True, text=True, timeout=45,
            )
        head = subprocess.run(["git", "-C", str(dst), "rev-parse", "--short=8", "HEAD"],
                              capture_output=True, text=True).stdout.strip()
        # Check open PRs and non-main branches via gh api
        prs_raw = subprocess.run(
            ["gh", "api", f"repos/Foundation-0/{repo}/pulls?state=open&per_page=30"],
            capture_output=True, text=True, timeout=20
        )
        br_raw = subprocess.run(
            ["gh", "api", f"repos/Foundation-0/{repo}/branches?per_page=30"],
            capture_output=True, text=True, timeout=20
        )
        prs = json.loads(prs_raw.stdout) if prs_raw.returncode == 0 else []
        brs = json.loads(br_raw.stdout) if br_raw.returncode == 0 else []
        non_main = [b["name"] for b in brs if b.get("name") not in ("main", "master", "gh-pages")]
        status_rows.append(f"{repo}@{head} prs={len(prs)} extra_br={len(non_main)}")
        if prs or non_main:
            pr_lines.append(f"## Foundation-0/{repo} (`{head}`)")
            if non_main:
                pr_lines.append(f"- Non-main branches: `{', '.join(non_main[:20])}`")
            for p in prs:
                pr_lines.append(
                    f"- PR #{p['number']} (`{p.get('head',{}).get('ref','?')}`, author=`{p.get('user',{}).get('login','?')}`, draft={p.get('draft')}): {p.get('title','')[:120]}"
                )
            pr_lines.append("")

    out_prs = Path(os.environ["HOME"]) / "Projects/expedition/scratch/DOSSIER_C_F0_OPEN_PRS.md"
    out_prs.write_text("\n".join(pr_lines) + "\n", encoding="utf-8")
    print("MIRROR_READY:", " | ".join(status_rows))
    print(f"OPEN_PRS_FILE: {out_prs} ({len(pr_lines)} lines)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
