#!/usr/bin/env python3
"""Parse DOSSIER_D_0THERNES_PORTFOLIO.md, build compact 95-repo table, mirror all proof repos."""
import os
import re
import subprocess
import sys
from pathlib import Path

def main() -> int:
    home = Path(os.environ["HOME"])
    src = home / "Projects/expedition/scratch/DOSSIER_D_0THERNES_PORTFOLIO.md"
    text = src.read_text(encoding="utf-8")

    # Split sections by "## `0thernes/<repo>`"
    blocks = re.split(r"\n## `0thernes/", text)
    entries = []
    for blk in blocks[1:]:
        hdr = blk.splitlines()[0]
        m = re.match(r"([^`]+)`\s*\(`([^`]+)`,\s*`([^`]+)`,\s*(\d+)\s*files,\s*(\d+)\s*KiB\)", hdr)
        if not m:
            continue
        name, sha, lang, nfiles, size_kb = m.group(1), m.group(2), m.group(3), int(m.group(4)), int(m.group(5))
        dm = re.search(r"\*\*Description:\*\*\s*(.+)", blk)
        desc = dm.group(1).strip() if dm else ""
        pm = re.search(r"\*\*Key proof/code/map files \((\d+) total.*?\):\*\*\s*(.+)", blk)
        nproof = int(pm.group(1)) if pm else 0
        pfiles = pm.group(2) if pm else ""
        nlean = len(re.findall(r"\.lean\b", pfiles))
        is_lean = (lang.lower() == "lean") or (nlean > 0) or ("lean" in desc.lower())
        has_proof = is_lean or nproof > 0 or any(
            k in (name + " " + desc).lower()
            for k in ("proof", "theorem", "frontier", "obstruction", "cayley", "clifford", "hadamard", "lattice", "spectral", "sandpile", "continuum", "atlas", "ramsey", "erdos", "zeta", "curvature", "bregman", "schur", "fold", "rigidity", "quotient", "fractal")
        )
        entries.append({
            "name": name, "sha": sha, "lang": lang, "nfiles": nfiles,
            "size_kb": size_kb, "desc": desc, "nproof": nproof, "nlean": nlean,
            "is_lean": is_lean, "has_proof": has_proof,
        })

    # Mirror any remaining proof/frontier repo <= 50 MB not yet cloned
    mirror_root = home / ".cache/0thernes-mirror"
    newly_cloned = []
    for e in entries:
        dst = mirror_root / e["name"]
        if (dst / ".git").is_dir():
            e["mirrored"] = True
            continue
        if e["has_proof"] and e["size_kb"] <= 50000:
            res = subprocess.run(
                ["git", "clone", "--depth", "1", f"https://github.com/0thernes/{e['name']}.git", str(dst)],
                capture_output=True, text=True, timeout=45,
            )
            e["mirrored"] = (res.returncode == 0 and (dst / ".git").is_dir())
            if e["mirrored"]:
                newly_cloned.append(e["name"])
        else:
            e["mirrored"] = False

    # Count actual .lean / .v / .py proof files on disk for mirrored repos
    for e in entries:
        dst = mirror_root / e["name"]
        if e["mirrored"]:
            lean_cnt = sum(1 for _ in dst.rglob("*.lean"))
            py_cnt = sum(1 for _ in dst.rglob("*.py"))
            tex_cnt = sum(1 for _ in dst.rglob("*.tex"))
            e["disk_lean"] = lean_cnt
            e["disk_py"] = py_cnt
            e["disk_tex"] = tex_cnt
        else:
            e["disk_lean"] = e["nlean"]
            e["disk_py"] = 0
            e["disk_tex"] = 0

    # Sort by disk_lean desc, then nproof desc
    entries.sort(key=lambda x: (-x["disk_lean"], -x["nproof"], x["name"]))

    out = [
        "# 0thernes Complete 95-Repo Proof & Frontier Index",
        "",
        f"- Total repos indexed: **{len(entries)}** | Mirrored locally (`$HOME/.cache/0thernes-mirror/`): **{sum(1 for e in entries if e['mirrored'])}** | Newly cloned: **{len(newly_cloned)}**",
        f"- Total `.lean` files on disk across mirrored `0thernes` repos: **{sum(e['disk_lean'] for e in entries)}** | Total `.py` files: **{sum(e['disk_py'] for e in entries)}**",
        "",
        "| Repo | Lang | Lean | Py | KeyFiles | Mirrored | Description |",
        "|---|---|---:|---:|---:|---|---|",
    ]
    for e in entries:
        out.append(
            f"| `{e['name']}` | `{e['lang']}` | {e['disk_lean']} | {e['disk_py']} | {e['nproof']} | {'Y' if e['mirrored'] else 'N'} | {e['desc'][:130]} |"
        )
    table_path = home / "Projects/expedition/scratch/DOSSIER_D_0THERNES_95_TABLE.md"
    table_path.write_text("\n".join(out) + "\n", encoding="utf-8")

    print(f"INDEXED={len(entries)} MIRRORED={sum(1 for e in entries if e['mirrored'])} NEWLY_CLONED={len(newly_cloned)} TOTAL_LEAN={sum(e['disk_lean'] for e in entries)} TOTAL_PY={sum(e['disk_py'] for e in entries)}")
    print("TOP_20_REPOS:")
    for e in entries[:20]:
        print(f"  {e['name']} [lean={e['disk_lean']},py={e['disk_py']}]: {e['desc'][:95]}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
