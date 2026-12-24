#!/usr/bin/env python3
"""Read targeted middle slices of repos 44-45 and papers 34, 35, 36, 37 without truncation."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def repo_summary(step, name):
    txt = (BASE / str(step) / "output.txt").read_text(errors="replace")
    print(f"=== REPO {name} ({len(txt)} chars) ===")
    for line in txt.splitlines():
        if any(k in line.lower() for k in ["license", "mit", "apache", "gpl", "bsd", "copyright", " (file,", " (dir)", "lean-toolchain", "sorry", "axiom"]):
            print(" ", line[:145])

repo_summary(43, "kohillyang/SGHAQuant")
repo_summary(44, "Jue-Xu/Lean-Trotter")
repo_summary(45, "hongseok-yang/automata-catalan-symmetry-release")
