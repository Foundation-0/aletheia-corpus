#!/usr/bin/env python3
"""Extract key mathematical definitions, theorems, and numbers from Papers 2, 3, 4, 5."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def dump(step, ranges, name):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n==================== [{step}] {name} ({len(lines)}L) ====================")
    for a, b, tag in ranges:
        print(f"--- {tag} (L{a}-L{b}) ---")
        print("\n".join(lines[a-1:b]))

# Paper 2: 2611.37100 (1693L) - Hadamard instability on 4-bit ViTs
dump(34, [(1, 140, "Abstract+Intro"), (220, 480, "Method/Localization/Theory"), (620, 760, "Main Results")], "2611.37100 Hadamard Instability")
