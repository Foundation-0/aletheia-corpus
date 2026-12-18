# Pillar 6 — Forensic Audit of OpenAI Family 159 (`openai-math-verify`) & Companion Hygiene Verification

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`)  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`  
**License:** Apache-2.0

## Overview
This self-contained package resolves **Dossier Points 30, 45, and 46** with SHA-256-pinned, line-numbered forensic evidence:
1. **OpenAI `openai-math-verify` Family 159 (`OAI/Combinatorics/Progressions/`, 4,774 Lean 4.34.1 files):**
   - `0` `sorry`/`admit` placeholders, `0` custom `axiom` declarations, `53` double-log hits, `0` single-log exponential hits.
   - **Statement-Fidelity Mismatch Isolated:** `CONTENTS.md:L3793–3806` and `overview.tex:L405` advertise single-log quasipolynomial $r_k(N) \le C_k N \exp(-c_k (\log N)^{\varepsilon_k})$, whereas `Model.lean:L31–38` and `Conclusions.lean:L26–39` prove ONLY double-log super-polylogarithmic $r_k(N) \le C N \exp(-c (\log\log N)^{1+\eta})$.
   - **Root Cause Traced:** `UniformRelativePatchSource.lean:L450–472` ($\exp(U) \le N$) + `DensityBoundFromInvariant.lean:L51–88`.
2. **Dossier Point 45 (`zero-error-torus-frontier`):** All 4 Lovász bounds $\vartheta(C_n)$ ($n \in \{25, 27, 29, 31\}$) in `data/witnesses.json` match $\frac{n\cos(\pi/n)}{1+\cos(\pi/n)}$ to within $5\times 10^{-11}$.
3. **Dossier Point 46 (`simplex-laver-frontier`):** 18 files cite Mazzotta's canonical DOI `10.46298/cm.12763` with `0` legacy wrong DOIs.

## Reproducibility
```powershell
python audit_family159.py
```
Outputs fresh SHA-256-pinned verification receipts to `audit_results.json`.

## Artifacts
- `audit_family159.py` — reproducible static scanner & numerical verifier
- `audit_results.json` — SHA-256-pinned verification receipt
- `OPENAI_FAMILY159_AUDIT.md` — detailed forensic engineering report
- `paper/main.tex` — AMS-LaTeX audit white paper
- `dist/Donahue_2026_openai_family159_forensic_audit.pdf` — visually verified publication PDF
- `dist/arxiv_submission.tar.gz` — clean-room arXiv source bundle
- `CLAIMS.md`, `LIMITATIONS.md`, `CITATION.cff`, `LICENSE`, `CHECKSUMS.sha256`
