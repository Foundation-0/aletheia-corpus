#!/usr/bin/env python3
"""SOP-9 + SOP-18 read-only excavation and shallow mirror of facebookresearch/atlas-lean."""
import json
import os
import subprocess
import sys
from pathlib import Path

REPO = "facebookresearch/atlas-lean"

def gh_json(endpoint: str):
    res = subprocess.run(["gh", "api", endpoint], capture_output=True, text=True, timeout=25)
    if res.returncode != 0:
        return None
    try:
        return json.loads(res.stdout)
    except Exception:
        return None

def main() -> int:
    home = Path(os.environ["HOME"])
    meta = gh_json(f"repos/{REPO}")
    if not meta or meta.get("private") is not False:
        print(f"ERROR: could not verify public repo {REPO}")
        return 1
    branch = meta.get("default_branch", "main")
    stars = meta.get("stargazers_count", 0)
    desc = (meta.get("description") or "").strip()
    size_kb = meta.get("size", 0)

    brs = gh_json(f"repos/{REPO}/branches?per_page=50") or []
    extra_brs = [b["name"] for b in brs if isinstance(b, dict) and b.get("name") != branch]
    prs = gh_json(f"repos/{REPO}/pulls?state=open&per_page=30") or []

    dst = home / ".cache/atlas-lean-mirror"
    if (dst / ".git").is_dir():
        subprocess.run(["git", "-C", str(dst), "fetch", "--depth", "1", "origin", "HEAD"],
                       capture_output=True, text=True, timeout=45)
        subprocess.run(["git", "-C", str(dst), "reset", "--hard", "FETCH_HEAD"],
                       capture_output=True, text=True, timeout=30)
    else:
        subprocess.run(
            ["git", "clone", "--depth", "1", f"https://github.com/{REPO}.git", str(dst)],
            capture_output=True, text=True, timeout=90,
        )

    head = subprocess.run(["git", "-C", str(dst), "rev-parse", "--short=8", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    all_files = sorted(str(p.relative_to(dst)) for p in dst.rglob("*") if p.is_file() and ".git" not in p.parts)
    lean_files = [f for f in all_files if f.endswith(".lean")]
    py_files = [f for f in all_files if f.endswith(".py")]
    md_files = [f for f in all_files if f.endswith(".md")]

    lines = [
        f"# Portal Excavation: `{REPO}` (`{head}`, stars={stars}, {size_kb} KiB)",
        "",
        f"- **Description:** {desc}",
        f"- **Default branch:** `{branch}` | **Extra branches ({len(extra_brs)}):** `{', '.join(extra_brs[:20]) if extra_brs else 'none'}`",
        f"- **Open PRs ({len(prs)}):** " + ("; ".join(f"#{p['number']}:{p.get('title','')[:70]}" for p in prs[:15]) if prs else "none"),
        f"- **Local mirror:** `$HOME/.cache/atlas-lean-mirror/` (`{len(all_files)}` files: `{len(lean_files)}` `.lean`, `{len(py_files)}` `.py`, `{len(md_files)}` `.md`)",
        "",
        "## Top-Level & Key Files",
        "```",
        "\n".join(all_files[:120]),
        "```",
    ]
    out = home / "Projects/expedition/scratch/DOSSIER_G_ATLAS_LEAN.md"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(f"REPO={REPO} HEAD={head} STARS={stars} SIZE_KB={size_kb} FILES={len(all_files)} LEAN={len(lean_files)} PY={len(py_files)} MD={len(md_files)} EXTRA_BR={len(extra_brs)} OPEN_PR={len(prs)}")
    print(f"DESC: {desc[:150]}")
    print("TOP_ENTRIES:", ", ".join(sorted(p.name for p in dst.iterdir() if p.name != ".git")[:20]))
    return 0

if __name__ == "__main__":
    sys.exit(main())
