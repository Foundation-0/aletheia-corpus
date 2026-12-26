#!/usr/bin/env python3
"""Inspect structure, theorems, equations, and GitHub links of Pulse #7 full-text papers."""
import pathlib
import re

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")
PAPERS = [
    (33, "2611.07410", "Spectral symmetry fingerprints in equivariant representations"),
    (34, "2611.37100", "Localizing and Fixing the Instability of Hadamard Rotations on 4-bit ViTs"),
    (35, "2611.27359", "Trotter Error Bounds in Lean 4 (4th-Order Suzuki)"),
    (36, "2609.05005", "Computational Obstruction to Swapping Area and Dinv (q,t-Catalan)"),
    (37, "2606.14521", "Exact Lyapunov spectra of affine cellular automata and parity rule on networks"),
]

for step, pid, short in PAPERS:
    p = BASE / str(step) / "output.txt"
    txt = p.read_text(errors="replace")
    lines = txt.splitlines()
    gh = sorted(set(re.findall(r"https?://github\.com/[\w.-]+/[\w.-]+", txt)))
    urls = sorted(set(re.findall(r"https?://[^\s\)\]>\"']+", txt)))
    urls = [u for u in urls if "github.com" in u or "huggingface.co" in u or "gitlab" in u or "zenodo" in u]
    # Find theorem / proposition / lemma / section headings
    hits = []
    for idx, line in enumerate(lines, 1):
        s = line.strip()
        if re.match(r"^(\d+(\.\d+)*\s+[A-Z]|Theorem\s+\d|Proposition\s+\d|Lemma\s+\d|Corollary\s+\d|Definition\s+\d|Conjecture\s+\d)", s):
            if len(s) < 160:
                hits.append(f"L{idx}: {s}")
    print(f"================ [{step}] {pid} | {len(txt)} chars, {len(lines)} lines ================")
    print("URLS:", urls[:8])
    print("FIRST 20 LINES:")
    for l in lines[:20]:
        if l.strip():
            print("  ", l[:140])
    print(f"STRUCTURE ({len(hits)} markers, showing first 25):")
    for h in hits[:25]:
        print("  ", h)
