#!/usr/bin/env python3
"""SOP-9 + SOP-10 full public portfolio excavation & shallow mirror for teorth and tsotchke."""
import base64
import json
import os
import subprocess
import sys
from pathlib import Path

USERS = ["teorth", "tsotchke"]

def gh_json(endpoint: str):
    res = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True, timeout=25)
    if res.returncode != 0:
        return None
    try:
        return json.loads(res.stdout)
    except Exception:
        return None

def excavate_user(user: str, tag: str):
    home = Path(os.environ["HOME"])
    repos = []
    for page in range(1, 5):
        batch = gh_json(f"users/{user}/repos?type=owner&sort=updated&per_page=100&page={page}")
        if not isinstance(batch, list) or not batch:
            break
        repos.extend(batch)
        if len(batch) < 100:
            break

    mirror_root = home / f".cache/{user}-mirror"
    mirror_root.mkdir(parents=True, exist_ok=True)

    table_lines = [
        f"# GitHub Portfolio Table: `{user}` (SOP-9 + SOP-10 Read-Only Snapshot)",
        "",
        f"- Total public owner repos: **{len(repos)}**",
        "",
        "| Repo | Fork | Stars | Lang | SizeKB | Lean | Py | ExtraBr | OpenPR | Mirrored | Description |",
        "|---|---|---:|---|---:|---:|---:|---:|---:|---|---|",
    ]
    detail_blocks = []
    cloned = []
    total_lean = 0

    for r in repos:
        if r.get("private") is not False:
            continue
        name = r["name"]
        is_fork = bool(r.get("fork"))
        stars = r.get("stargazers_count", 0)
        lang = r.get("language") or "-"
        size_kb = int(r.get("size", 0))
        branch = r.get("default_branch", "main")
        desc = (r.get("description") or "").replace("|", "/").strip()[:130]

        commit = gh_json(f"repos/{user}/{name}/commits/{branch}")
        sha = (commit.get("sha") or "?")[:8] if isinstance(commit, dict) else "?"

        brs = gh_json(f"repos/{user}/{name}/branches?per_page=30") or []
        extra_brs = [b["name"] for b in brs if isinstance(b, dict) and b.get("name") not in (branch, "gh-pages")]

        prs = gh_json(f"repos/{user}/{name}/pulls?state=open&per_page=20") or []
        pr_list = [f"#{p['number']}:{p.get('title','')[:60]}" for p in prs if isinstance(p, dict)]

        tree = gh_json(f"repos/{user}/{name}/git/trees/{branch}?recursive=1")
        all_paths = []
        if isinstance(tree, dict) and isinstance(tree.get("tree"), list):
            all_paths = [e["path"] for e in tree["tree"] if e.get("type") == "blob"]

        lean_paths = [p for p in all_paths if p.endswith(".lean")]
        py_paths = [p for p in all_paths if p.endswith(".py")]
        proof_paths = [
            p for p in all_paths
            if p.endswith((".lean", ".v", ".tex", ".scm", ".esk", ".cpp", ".hpp", ".rs", ".py"))
            or any(k in p.lower() for k in ("proof", "theorem", "lemma", "spec", "math", "theory", "continuum", "docs/"))
        ]

        # Shallow-mirror non-fork repos (and Lean/proof forks) up to 150 MB
        mirrored = False
        if (not is_fork or len(lean_paths) > 0) and size_kb <= 150000 and len(cloned) < 40:
            dst = mirror_root / name
            if (dst / ".git").is_dir():
                subprocess.run(["git", "-C", str(dst), "fetch", "--depth", "1", "origin", "HEAD"],
                               capture_output=True, text=True, timeout=30)
                subprocess.run(["git", "-C", str(dst), "reset", "--hard", "FETCH_HEAD"],
                               capture_output=True, text=True, timeout=30)
            else:
                subprocess.run(
                    ["git", "clone", "--depth", "1", f"https://github.com/{user}/{name}.git", str(dst)],
                    capture_output=True, text=True, timeout=60,
                )
            if (dst / ".git").is_dir():
                mirrored = True
                cloned.append(name)

        disk_lean = sum(1 for _ in (mirror_root / name).rglob("*.lean")) if mirrored else len(lean_paths)
        disk_py = sum(1 for _ in (mirror_root / name).rglob("*.py")) if mirrored else len(py_paths)
        total_lean += disk_lean

        table_lines.append(
            f"| `{name}` | {'Y' if is_fork else 'N'} | {stars} | `{lang}` | {size_kb} | {disk_lean} | {disk_py} | {len(extra_brs)} | {len(pr_list)} | {'Y' if mirrored else 'N'} | {desc} |"
        )

        readme = gh_json(f"repos/{user}/{name}/readme")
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

        detail_blocks.append(f"\n## `{user}/{name}` (`{sha}`, `{lang}`, {len(all_paths)} files, {size_kb} KiB, fork={is_fork})\n")
        if desc:
            detail_blocks.append(f"**Description:** {desc}\n")
        if extra_brs:
            detail_blocks.append(f"**Non-default branches:** `{', '.join(extra_brs[:15])}`\n")
        if pr_list:
            detail_blocks.append(f"**Open PRs:** `{' ; '.join(pr_list[:10])}`\n")
        if proof_paths:
            detail_blocks.append(
                f"**Key files ({len(proof_paths)} total, showing up to 25):** `"
                + "`, `".join(proof_paths[:25]) + "`\n"
            )
        if snippet:
            detail_blocks.append("```markdown\n" + "\n".join(snippet) + "\n```\n")

    table_path = home / f"Projects/expedition/scratch/DOSSIER_{tag}_{user.upper()}_TABLE.md"
    full_path = home / f"Projects/expedition/scratch/DOSSIER_{tag}_{user.upper()}_PORTFOLIO.md"
    table_path.write_text("\n".join(table_lines) + "\n", encoding="utf-8")
    full_path.write_text("\n".join(table_lines) + "\n\n---\n" + "".join(detail_blocks), encoding="utf-8")
    print(f"USER={user} REPOS={len(repos)} CLONED={len(cloned)} TOTAL_LEAN={total_lean} FULL_BYTES={full_path.stat().st_size}")
    print(f"  TOP_CLONED({user}): {', '.join(cloned[:15])}")

def main() -> int:
    excavate_user("teorth", "E")
    excavate_user("tsotchke", "F")
    return 0

if __name__ == "__main__":
    sys.exit(main())
