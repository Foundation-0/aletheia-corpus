#!/usr/bin/env python3
"""Read targeted mathematical hearts of P4 (36) and P5 (37)."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def slice_txt(step, a, b, title):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n=== [{step}] {title} (L{a}-L{b}) ===")
    print("\n".join(lines[a-1:b]))

# P4 (36): Thm 1.3-1.4 proof overview + formalization summary
slice_txt(36, 255, 430, "2609.05005 Thm 1.3-1.4 Proof Strategy & Lean Audit")
# P5 (37): Boolean Jacobian + Network Parity Rule theorem
slice_txt(37, 270, 520, "2606.14521 Boolean Jacobian & Spectral Theorem")
slice_txt(37, 1340, 1560, "2606.14521 Parity Rule on Arbitrary Networks")
