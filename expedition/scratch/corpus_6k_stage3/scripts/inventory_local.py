"""Inventory Pure-Init Lean 4.36.0 theorems across local public Foundation-0 / Moissanite-Labs checkouts."""
from __future__ import annotations

import pathlib
import re

ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects")
PUB = ROOT / "expedition" / "publish"

CANDIDATES = [
    ("Foundation-0/continuum", PUB / "continuum-wave-a"),
    ("Foundation-0/continuum", PUB / "continuum-wave-b1"),
    ("Foundation-0/continuum", PUB / "continuum-wave-b2"),
    ("Foundation-0/continuum", PUB / "continuum-wave-c1"),
    ("Foundation-0/continuum", PUB / "continuum-wave-c2"),
    ("Foundation-0/continuum", PUB / "continuum-wave-c4"),
    ("Foundation-0/continuum", PUB / "continuum-wave-c5"),
    ("Foundation-0/continuum", PUB / "continuum"),
    ("Foundation-0/math0", PUB / "math0-wave-a"),
    ("Foundation-0/math0", ROOT / "math0"),
    ("Foundation-0/aletheia", PUB / "aletheia-s168-velocity-engine"),
    ("Foundation-0/aletheia", PUB / "aletheia-s160-wave21-operators"),
    ("Foundation-0/bayt-al-hikma", PUB / "bayt-al-hikma"),
    ("Foundation-0/bayt-al-hikma", PUB / "bayt-al-hikma-exact-witnesses"),
    ("Foundation-0/bayt-al-hikma", PUB / "bayt-al-hikma-socratic-seminar"),
    ("Foundation-0/incentre-lattices", PUB / "incentre-lattices-maraldi-study"),
    ("Foundation-0/cave-expedition", PUB / "cave-expedition"),
    ("Foundation-0/quotient-lp-bounds", PUB / "quotient-lp-bounds-timecut-duality"),
    ("Foundation-0/point-charges", PUB / "point-charges-s21d-r2"),
    ("Moissanite-Labs/transverse-interp", ROOT / "transverse-interp"),
    ("Moissanite-Labs/transverse-interp", PUB / "transverse-interp-wave-c1"),
    ("Moissanite-Labs/holoemit", ROOT / "holoemit"),
    ("Moissanite-Labs/holosphere", ROOT / "holosphere"),
    ("Moissanite-Labs/weft-loom", PUB / "weft-loom-pr46"),
    ("Moissanite-Labs/siliquant", PUB / "siliquant-s163-ternary-a16-carving"),
    ("Moissanite-Labs/siliquant", PUB / "siliquant-s165-hadwiger-john"),
    ("Moissanite-Labs/siliquant", PUB / "siliquant-s167-es-holosphere"),
    ("Moissanite-Labs/silikernels", ROOT / "silikernels"),
]

MATHLIB_RE = re.compile(r"(?m)^\s*import\s+Mathlib\b")
THM_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*(?:theorem|lemma)\s+"
)
DEF_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*(?:def|abbrev|structure|inductive)\s+"
)

for repo, path in CANDIDATES:
    if not path.is_dir():
        print(f"MISSING  {repo:34s} {path.name}")
        continue
    files = [f for f in path.rglob("*.lean") if ".lake" not in f.parts and ".git" not in f.parts]
    mathlib_f = 0
    pure_f = 0
    thms = 0
    defs = 0
    for f in files:
        txt = f.read_text(encoding="utf-8", errors="replace")
        if MATHLIB_RE.search(txt):
            mathlib_f += 1
            continue
        pure_f += 1
        thms += len(THM_RE.findall(txt))
        defs += len(DEF_RE.findall(txt))
    print(f"{repo:34s} {path.name:35s} files={len(files):3d} pure_f={pure_f:3d} mathlib={mathlib_f:3d} thms={thms:4d} defs={defs:4d}")
