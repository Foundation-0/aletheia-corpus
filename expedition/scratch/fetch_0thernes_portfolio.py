#!/usr/bin/env python3
"""SOP-9 + SOP-10 full public portfolio excavation for GitHub user 0thernes (read-only)."""
import base64
import json
import os
import subprocess
import sys
from pathlib import Path

USER = "0thernes"

def gh_json(endpoint: str):
    res = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True, timeout=25)
    if res.returncode != 0:
        return None
    try:
        return json.loads(res.stdout)
    except Exception:
        return None

def main() -> int:
    repos = []
    for page in range(1, 5):
        batch = gh_json(f"users/{USER}/repos?type=owner&sort=updated&per_page=100&page={page}")
        if not isinstance(batch, list) or not batch:
            break
        repos.extend(batch)
        if len(batch) < 100:
            break

    # Also check public gists / orgs just in case
    orgs = gh_json(f"users/{USER}/orgs") or []
    org_names = [o.get("login", "") for o in orgs if isinstance(o, dict)]

    mirror_root = Path(os.environ["HOME"]) / ".cache/0thernes-mirror"
    mirror_root.mkdir(parents=True, exist_ok=True)

    lines = [
        f"# GitHub Portfolio Excavation: `{USER}` (SOP-9 + SOP-10 Read-Only Snapshot)",
        "",
        f"- Total public owner repos found: **{len(repos)}**",
        f"- Public orgs: `{', '.join(org_names) if org_names else 'none'}`",
        "",
        "| Repo | Stars | Lang | Head | Extra Branches | Open PRs | Description |",
        "|---|---:|---|---|---|---|---|",
    ]
    detail_blocks = []
    cloned = []

    for r in repos:
        if r.get("private") is not False:
            continue
        name = r["name"]
        stars = r.get("stargazers_count", 0)
        lang = r.get("language") or "-"
        branch = r.get("default_branch", "main")
        desc = (r.get("description") or "").replace("|", "/").strip()[:140]
        fork_tag = " [fork]" if r.get("fork") else ""

        commit = gh_json(f"repos/{USER}/{name}/commits/{branch}")
        sha = (commit.get("sha") or "?")[:8] if isinstance(commit, dict) else "?"

        brs = gh_json(f"repos/{USER}/{name}/branches?per_page=30") or []
        extra_brs = [b["name"] for b in brs if isinstance(b, dict) and b.get("name") not in (branch, "gh-pages")]

        prs = gh_json(f"repos/{USER}/{name}/pulls?state=open&per_page=20") or []
        pr_list = [f"#{p['number']}:{p.get('title','')[:60]}" for p in prs if isinstance(p, dict)]

        lines.append(
            f"| `{name}`{fork_tag} | {stars} | `{lang}` | `{sha}` | `{len(extra_brs)}` | `{len(pr_list)}` | {desc} |"
        )

        # Inspect tree (recursive, capped) to locate Lean/Coq/Python/proof/theorem files
        tree = gh_json(f"repos/{USER}/{name}/git/trees/{branch}?recursive=1")
        all_paths = []
        if isinstance(tree, dict) and isinstance(tree.get("tree"), list):
            all_paths = [e["path"] for e in tree["tree"] if e.get("type") == "blob"]

        proof_paths = [
            p for p in all_paths
            if p.endswith((".lean", ".v", ".thy", ".agda", ".mm", ".py"))
            or any(k in p.lower() for k in ("proof", "theorem", "lemma", "conjecture", "problem", "map", "index", "atlas", "lean"))
        ]

        # Shallow-clone every non-fork repo (and any fork with proof files) up to 25 repos
        size_kb = r.get("size", 0)
        if (not r.get("fork") or proof_paths) and size_kb <= 200000 and len(cloned) < 30:
            dst = mirror_root / name
            if (dst / ".git").is_dir():
                subprocess.run(["git", "-C", str(dst), "fetch", "--depth", "1", "origin", "HEAD"],
                               capture_output=True, text=True, timeout=30)
                subprocess.run(["git", "-C", str(dst), "reset", "--hard", "FETCH_HEAD"],
                               capture_output=True, text=True, timeout=30)
            else:
                subprocess.run(
                    ["git", "clone", "--depth", "1", f"https://github.com/{USER}/{name}.git", str(dst)],
                    capture_output=True, text=True, timeout=45,
                )
            if (dst / ".git").is_dir():
                cloned.append(name)

        # Fetch README snippet
        readme = gh_json(f"repos/{USER}/{name}/readme")
        snippet = []
        if isinstance(readme, dict) and readme.get("content"):
            try:
                raw = base64.b64decode(readme["content"]).decode("utf-8", errors="replace")
                for ln in raw.splitlines():
                    s = ln.rstrip()
                    if s:
                        snippet.append(s[:160])
                    if len(snippet) >= 28:
                        break
            except Exception:
                pass

        detail_blocks.append(f"\n## `{USER}/{name}` (`{sha}`, `{lang}`, {len(all_paths)} files, {size_kb} KiB)\n")
        if desc:
            detail_blocks.append(f"**Description:** {desc}\n")
        if extra_brs:
            detail_blocks.append(f"**Non-default branches:** `{', '.join(extra_brs[:15])}`\n")
        if pr_list:
            detail_blocks.append(f"**Open PRs:** `{' ; '.join(pr_list[:10])}`\n")
        if proof_paths:
            detail_blocks.append(
                f"**Key proof/code/map files ({len(proof_paths)} total, showing up to 25):** `"
                + "`, `".join(proof_paths[:25]) + "`\n"
            )
        if snippet:
            detail_blocks.append("```markdown\n" + "\n".join(snippet) + "\n```\n")

    out_path = Path(os.environ["HOME"]) / "Projects/expedition/scratch/DOSSIER_D_0THERNES_PORTFOLIO.md"
    out_path.write_text("\n".join(lines) + "\n\n---\n" + "".join(detail_blocks), encoding="utf-8")
    print(f"0THERNES_REPOS={len(repos)} CLONED={len(cloned)} ORGS={org_names}")
    print(f"CLONED_LIST: {', '.join(cloned)}")
    print(f"DOSSIER_D: {out_path} ({out_path.stat().st_size} B)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
