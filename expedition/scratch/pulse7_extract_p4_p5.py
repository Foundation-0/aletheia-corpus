#!/usr/bin/env python3
"""Extract Paper 4 (2609.05005 Catalan Automata Obstruction) and Paper 5 (2606.14521 Exact Lyapunov Spectra)."""
import pathlib

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def dump(step, ranges, name):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n==================== [{step}] {name} ({len(lines)}L) ====================")
    for a, b, tag in ranges:
        print(f"--- {tag} (L{a}-L{b}) ---")
        print("\n".join(lines[a-1:b]))

# Paper 4: 2609.05005 (8735L)
dump(36, [(170, 360, "Main Theorems 1.1-1.4 & Proof Overview"), (1350, 1520, "WRP Definition")], "2609.05005 Catalan Obstruction")

# Paper 5: 2606.14521 (2074L)
dump(37, [(1, 130, "Abstract+Intro"), (280, 600, "Boolean Jacobian & Exact Lyapunov Theorem"), (1100, 1320, "Parity Rule on Networks & Benchmarks")], "2606.14521 Exact Lyapunov CA")
