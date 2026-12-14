#!/usr/bin/env python3
"""Read remaining exact formulas & repo licenses for Pulse #7 K-11 completeness."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

for step, name in [(44, "Jue-Xu/Lean-Trotter"), (45, "hongseok-yang/automata-catalan-symmetry-release")]:
    txt = (BASE / str(step) / "output.txt").read_text(errors="replace")
    print(f"\n=== REPO {name} ===")
    for line in txt.splitlines():
        if any(k in line for k in [" (file,", " (dir)", "SPDX", "MIT", "Apache", "BSD", "GPL", "License", "LICENSE", "lean-toolchain", "axiom", "sorry", "Admitted"]):
            print(" ", line[:140])
