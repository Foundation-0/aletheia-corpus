# A Cyclic Perfect One-Factorization of $K_{64}$

Companion manuscript and machine-checked verification bundle settling the smallest previously unresolved order ($K_{64}$) of Kotzig's Perfect One-Factorization Conjecture (1963).

## Contents

- `paper.tex` — Publication-ready LaTeX manuscript (`amsart`, standard arXiv packages only).
- `PerfectOneFactorization.lean` — Self-contained 172-line Lean `v4.36.0` (Mathlib) formal proof (`SHA-256: a4733e0d0ca930dda01cab96c24003825240aa69510b035b4fcc420cc3b3ceaf`).
- `verify_k64.py` — Zero-dependency Python 3 verifier that checks all 63 matchings, all 2,016 edges, all 1,953 Hamilton cycles without symmetry reduction, the coset-bridge decomposition on all 10 interior shifts, the exhaustive full automorphism group $\operatorname{Aut}(\mathcal{F}) \cong \mathbb{Z}_{63}$, and all Dinitz–Wallis train invariants reported in the paper.
- `arxiv-k64-p1f.tar.gz` — arXiv-ready source bundle containing `paper.tex` at the root plus `anc/PerfectOneFactorization.lean` and `anc/verify_k64.py` as official arXiv ancillary files (rebuild after editing author fields in `paper.tex`).

## Quick Verification

### 1. Independent Python Verification (~2 seconds)
```bash
python3 verify_k64.py
```

### 2. Lean 4.36.0 Formal Kernel Verification
Place `PerfectOneFactorization.lean` inside a Lean `v4.36.0` + Mathlib project and run:
```bash
lake env lean PerfectOneFactorization.lean
```
Expected axioms of `Conjectures.PerfectFactorsSixtyFour.PerfectOneFactorization`:
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`).

## Building the PDF / Submitting to arXiv

1. Replace the placeholder `\author`, `\address`, and `\email` fields near the top of `paper.tex` (marked `% TODO`).
2. Compile locally with TeX Live / MacTeX / Overleaf:
   ```bash
   pdflatex paper.tex && pdflatex paper.tex
   ```
3. To submit to arXiv (`math.CO`, optionally cross-listed with `cs.LO`):
   - Upload `paper.tex` directly (or upload `arxiv-k64-p1f.tar.gz` after updating the author fields).
   - Optionally attach `PerfectOneFactorization.lean` and `verify_k64.py` as arXiv ancillary files (`anc/`).
