#!/usr/bin/env python3
"""Deep technical extraction of theorems, formulas, and results from Pulse #7 papers (K-11 anti-skim)."""
import pathlib
import re

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

def dump_slice(step, start, end, label):
    lines = (BASE / str(step) / "output.txt").read_text(errors="replace").splitlines()
    print(f"\n===== [{step}] {label} (L{start}-L{end} of {len(lines)}) =====")
    print("\n".join(lines[start-1:end]))

# Paper 1: 2611.07410 (SymFP) - Preliminaries, Theorem 3, Cor 4, Prop 5, Spectral formulation
dump_slice(33, 148, 250, "2611.07410 Results 2.1")
dump_slice(33, 1890, 2180, "2611.07410 Fixed-subspace Thm3/Cor4/Prop5 + Spectral formulation")
