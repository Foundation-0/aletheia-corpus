#!/usr/bin/env python3
"""SOP-9 + SOP-18 read-only excavation & mirror of openai/math (incl. Euclidean geometry in asymptotic spectrum of tensors)."""
import json
import os
import subprocess
import sys
from pathlib import Path

REPO = "openai/math"
TARGET_SUBDIR = "preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026"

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

    brs = gh_json(f"repos/{REPO}/branches?per_page=50") or []
    extra_brs = [b["name"] for b in brs if isinstance(b, dict) and b.get("name") != branch]
    prs = gh_json(f"repos/{REPO}/pulls?state=open&per_page=30") or []

    dst = home / ".cache/openai-math-mirror"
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
    target_dir = dst / TARGET_SUBDIR
    target_files = sorted(str(p.relative_to(dst)) for p in target_dir.rglob("*") if p.is_file()) if target_dir.is_dir() else []

    # Extract text from any PDF in target_dir if pdftotext exists and no .tex exists
    extracted_txt = []
    for rel in target_files:
        fp = dst / rel
        if fp.suffix.lower() == ".pdf":
            txt_out = home / "Projects/expedition/scratch" / (fp.stem + "_extracted.txt")
            r = subprocess.run(["pdftotext", str(fp), str(txt_out)], capture_output=True, text=True, timeout=30)
            if r.returncode == 0 and txt_out.is_file():
                extracted_txt.append(f"$HOME/Projects/expedition/scratch/{txt_out.name} ({txt_out.stat().st_size} B)")

    preprints = sorted(p.name for p in (dst / "preprints").iterdir() if p.is_dir()) if (dst / "preprints").is_dir() else []

    lines = [
        f"# Portal Excavation: `{REPO}` (`{head}`, stars={stars})",
        "",
        f"- **Description:** {desc}",
        f"- **Default branch:** `{branch}` | **Extra branches ({len(extra_brs)}):** `{', '.join(extra_brs[:20]) if extra_brs else 'none'}`",
        f"- **Open PRs ({len(prs)}):** " + ("; ".join(f"#{p['number']}:{p.get('title','')[:70]}" for p in prs[:15]) if prs else "none"),
        f"- **Local mirror:** `$HOME/.cache/openai-math-mirror/` (`{len(all_files)}` files total)",
        f"- **All preprints in repo ({len(preprints)}):**",
    ]
    for pp in preprints:
        lines.append(f"  - `{pp}`")
    lines += [
        "",
        f"## Target Portal Files (`{TARGET_SUBDIR}`)",
    ]
    for tf in target_files:
        sz = (dst / tf).stat().st_size
        lines.append(f"- `{tf}` ({sz} B)")
    if extracted_txt:
        lines += ["", "## PDF Text Extractions"] + [f"- `{x}`" for x in extracted_txt]
    lines += ["", "## Full File Listing (up to 150)", "```", *all_files[:150], "```"]

    out = home / "Projects/expedition/scratch/DOSSIER_H_OPENAI_MATH.md"
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(f"REPO={REPO} HEAD={head} FILES={len(all_files)} PREPRINTS={len(preprints)} TARGET_FILES={len(target_files)} EXTRACTED={len(extracted_txt)}")
    print("PREPRINTS:", ", ".join(preprints[:15]))
    print("TARGET_FILES:", ", ".join(target_files[:10]))
    return 0

if __name__ == "__main__":
    sys.exit(main())
