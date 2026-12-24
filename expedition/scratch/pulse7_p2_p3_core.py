#!/usr/bin/env python3
"""Read targeted mathematical hearts of P2 (34), P3 (35), P4 (36), P5 (37)."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def slice_txt(step, a, b, title):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n=== [{step}] {title} (L{a}-L{b}) ===")
    print("\n".join(lines[a-1:b]))

# P2 (34): Section 3 & 4 (cause of failure, GH, S and A)
slice_txt(34, 210, 440, "2611.37100 Sec 3-4 Localization + GH + S,A")
# P3 (35): Thm 3.3 + Sec 6 numerical consequences
slice_txt(35, 840, 960, "2611.27359 Thm 3.3 Sharp Coefficient")
slice_txt(35, 1550, 1685, "2611.27359 Sec 6 Numerical Step Counts")
