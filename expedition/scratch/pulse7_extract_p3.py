#!/usr/bin/env python3
"""Extract Paper 3 (2611.27359 Trotter Lean 4) & Paper 4 (2609.05005 Catalan Obstruction) & Paper 5 (2606.14521 Lyapunov CA)."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def dump(step, ranges, name):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n==================== [{step}] {name} ({len(lines)}L) ====================")
    for a, b, tag in ranges:
        print(f"--- {tag} (L{a}-L{b}) ---")
        print("\n".join(lines[a-1:b]))

# Paper 3: 2611.27359 (Trotter Lean 4)
dump(35, [(210, 310, "Thm 2.1"), (500, 610, "Sec 3.1 + Cor 3.1"), (755, 920, "Thm 3.2 + Thm 3.3"), (1320, 1550, "Cor 4.2/4.3 + What Lean Checks + Numbers")], "2611.27359 Trotter Lean 4")
