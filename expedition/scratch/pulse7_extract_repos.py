#!/usr/bin/env python3
"""Deep extraction of Papers 2-5 and GitHub repo metadata/licenses (K-11 anti-skim)."""
import pathlib
import re

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def show_repo(step, name):
    txt = (BASE / str(step) / "output.txt").read_text(errors="replace")
    print(f"\n================ REPO [{step}] {name} ({len(txt)} chars) ================")
    # Show tree/listing and license mention
    lines = txt.splitlines()
    for i, l in enumerate(lines[:120]):
        print(l[:150])
    lic_hits = [l for l in lines if "license" in l.lower() or "mit" in l.lower() or "apache" in l.lower() or "gpl" in l.lower()]
    print("LICENSE HITS:", lic_hits[:10])

show_repo(43, "kohillyang/SGHAQuant")
show_repo(44, "Jue-Xu/Lean-Trotter")
show_repo(45, "hongseok-yang/automata-catalan-symmetry-release")
