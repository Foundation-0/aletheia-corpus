#!/usr/bin/env python3
"""Read-only scanner for internal IDs across Wave A Lean source trees."""
import re
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
DIRS = {
    "s256": EXP / "track-s256-resistance-solg-lean" / "arm_a_lean",
    "s259a": EXP / "track-s259-wall-breaker-continuum" / "arm_a_lean_adelic" / "Lean",
    "s260a1": EXP / "track-s260-trigcreal-unconditional-upgrade" / "arm1_niven_engine" / "Lean",
    "s260a3": EXP / "track-s260-trigcreal-unconditional-upgrade" / "arm3_s249_nonade_upgrade" / "Lean",
    "s261a1": EXP / "track-s261-transverse-interpretability" / "arm1_smooth_dag_theory" / "lean",
}

PAT = re.compile(
    r"Track\s+S[0-9]|track-s[0-9]|S2[4-9][0-9]|s2[4-9][0-9]|EXP-Q[0-9]|"
    r"\bKG[-_][0-9A-Za-z_]+|\bSOP-[0-9]|\bCS-[0-9]|\bAUDIT-[0-9]|#[45][0-9]{3}|"
    r"\bSTRIKE-[0-9]|\bLOCK-C[0-9]|PREREG|Arm\s+[0-9A-D]\b|arm[0-9a-d]_|"
    r"set_option|expedition|/home/|/Users/|/root/"
)

for name, root in DIRS.items():
    hits = []
    for p in sorted(root.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            if "#print axioms" in line:
                continue
            if PAT.search(line):
                hits.append((p.relative_to(root).as_posix(), i, line.strip()[:140]))
    print(f"=== {name}: {len(hits)} non-print-axioms hits ===")
    for rel, i, ln in hits[:40]:
        print(f"  {rel}:{i}: {ln}")
    if len(hits) > 40:
        print(f"  ... (+{len(hits) - 40} more)")
