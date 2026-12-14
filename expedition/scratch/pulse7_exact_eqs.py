#!/usr/bin/env python3
"""Read remaining exact equation slices of P2, P3, P5."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def dump(step, a, b, title):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n=== [{step}] {title} (L{a}-L{b}) ===")
    print("\n".join(lines[a-1:b]))

dump(34, 300, 495, "2611.37100 Sec 3+4 Collected Coord + GH + S,A")
dump(35, 835, 925, "2611.27359 Thm 3.3")
dump(37, 360, 480, "2606.14521 Boolean Jacobian def + F2 nuance")
dump(37, 1555, 1730, "2606.14521 Sec 4.2-4.3 Network spectrum & bounds")
