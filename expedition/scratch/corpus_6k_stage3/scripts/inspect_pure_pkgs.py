"""Inspect package lakefiles and Mathlib usage in local public repos."""
from __future__ import annotations

import pathlib
import re

PUB = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish")
ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects")

REPOS = [
    ("math0-wave-a", PUB / "math0-wave-a"),
    ("aletheia-s168", PUB / "aletheia-s168-velocity-engine"),
    ("weft-loom-pr46", PUB / "weft-loom-pr46"),
    ("transverse-interp", ROOT / "transverse-interp"),
    ("holosphere", ROOT / "holosphere"),
    ("siliquant-s163", PUB / "siliquant-s163-ternary-a16-carving"),
    ("siliquant-s165", PUB / "siliquant-s165-hadwiger-john"),
    ("bayt-al-hikma-ew", PUB / "bayt-al-hikma-exact-witnesses"),
]

MATHLIB_IMPORT_RE = re.compile(r"(?m)^\s*import\s+(?:Mathlib|Batteries|Std\.Data\.HashMap|Aesop|Qq|ProofWidgets)\b")
MATHLIB_TACTIC_RE = re.compile(r"\b(?:linarith|nlinarith|norm_num|positivity|aesop|field_simp|polyrith|linear_combination|ring_nf|abel|noncomm_ring|ring)\b")
THM_RE = re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*(?:theorem|lemma)\s+")

for label, base in REPOS:
    if not base.is_dir():
        continue
    print(f"=== {label} ===")
    # Group by top 2 path segments or nearest lakefile dir
    lake_dirs = sorted({p.parent for p in list(base.rglob("lakefile.toml")) + list(base.rglob("lakefile.lean")) if ".lake" not in p.parts})
    lake_has_mathlib = {}
    for ld in lake_dirs:
        lf_txt = ""
        for fn in ("lakefile.toml", "lakefile.lean", "lake-manifest.json"):
            fp = ld / fn
            if fp.is_file():
                lf_txt += fp.read_text(errors="replace")
        has_m = bool(re.search(r"mathlib", lf_txt, re.IGNORECASE))
        lake_has_mathlib[ld] = has_m

    pure_files = 0
    pure_thms = 0
    mathlib_pkg_files = 0
    mathlib_tac_files = 0
    pure_pkgs = {}
    for f in sorted(base.rglob("*.lean")):
        if ".lake" in f.parts or ".git" in f.parts:
            continue
        # find nearest lake dir
        pkg_dir = None
        for parent in f.parents:
            if parent in lake_has_mathlib:
                pkg_dir = parent
                break
            if parent == base:
                break
        if pkg_dir is not None and lake_has_mathlib[pkg_dir]:
            mathlib_pkg_files += 1
            continue
        txt = f.read_text(errors="replace")
        if MATHLIB_IMPORT_RE.search(txt):
            mathlib_pkg_files += 1
            continue
        if MATHLIB_TACTIC_RE.search(txt):
            mathlib_tac_files += 1
            continue
        cnt = len(THM_RE.findall(txt))
        pure_files += 1
        pure_thms += cnt
        pk = pkg_dir.relative_to(base).as_posix() if pkg_dir else f.relative_to(base).parts[0]
        pure_pkgs[pk] = pure_pkgs.get(pk, 0) + cnt
    print(f"  pure_files={pure_files}, pure_thms={pure_thms}, skipped_mathlib_pkg={mathlib_pkg_files}, skipped_mathlib_tac={mathlib_tac_files}")
    for pk, c in sorted(pure_pkgs.items(), key=lambda kv: -kv[1])[:10]:
        print(f"    {pk:45s}: {c} thms")
