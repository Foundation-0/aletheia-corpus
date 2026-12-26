Conduct an exact-$\mathbb{Z}/\mathbb{Q}$ algebraic tomography of **`gori-two`** (Gale signed-permutation / tight-frame spectral optimality) and **`gori-seven`** (dims 3 & 4 Pfaffian / Gale certificates) in `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/{gori-two,gori-seven}` to certify the unformalized algebraic cores and stage Pure-`Init` Lean 4 (`v4.36.0`) formalization targets!

Working directory: `$HOME/Projects/expedition/scratch/mgpai22_gori_tomography` (create if missing).
Read-only portal sources (DO NOT modify `mgpai22_math_portal/`!):
1. `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/gori-two/` (`REVIEW.md`, `GoriTwo.lean`, TeX/paper & scripts).
2. `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/gori-seven/` (`REVIEW.md`, `GoriSeven.lean`, TeX/paper & scripts).

Tasks (ZERO floats in mathematical checks — exact `int` / `fractions.Fraction` ONLY!):
1. **`gori-two` Exact Algebraic Core (Gale Duality + Tight Frames):**
   - Extract the exact theorems, matrices, Gram/frame operators, Gale dual vectors, and signed-permutation claims from `gori-two`.
   - Independently verify in exact $\mathbb{Z}/\mathbb{Q}$ arithmetic (zero shared code with the repo's scripts!):
     - Gale duality identity ($V^\top G = 0$, exact rank/orthogonality, sign-matching/signed-permutation structure),
     - Tight-frame / spectral optimality identity ($\operatorname{tr}(G^2) \ge \frac{(\operatorname{tr} G)^2}{d}$ / Welch-Parseval equality iff tight frame $V V^\top = c I_d$, exact equality witnesses + strict perturbation / matched-null sharpness checks!).
   - Check whether ANY claim, edge case, or constant in `gori-two` has a gap, slack, or sharpness obstruction!
2. **`gori-seven` Exact Algebraic Core (Dims 3 & 4 Pfaffian / Gale / Plücker Certificates):**
   - Extract the exact dims 3 & 4 Pfaffian / Gale certificate identities and determinant/exterior-product bounds from `gori-seven`.
   - Independently verify in exact $\mathbb{Z}/\mathbb{Q}$ arithmetic:
     - Exact skew-symmetric Pfaffian identity $\det(A) = \operatorname{Pf}(A)^2$ for $4\times 4$ (and Grassmann–Plücker 3-term quadratic relation $p_{12}p_{34} - p_{13}p_{24} + p_{14}p_{23} = 0$!),
     - Exact Gale / orientation / volume-bound certificates from `gori-seven`, plus explicit sharpness / counterexample perturbations!
   - Check for ANY algebraic gap, hidden assumption, or unformalized lemma that cleanly closes `gori-seven/REVIEW.md`.
3. **Standalone Certified Python Verifier & Audit:**
   - Write `$HOME/Projects/expedition/scratch/mgpai22_gori_tomography/verify_gori_tomography.py` (ZERO bare `assert`s, ZERO floats, deterministic sorted-key JSON cert `GORI_TOMOGRAPHY_CERT.json` with SHA-256).
   - Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical & `FAILURES=0`.
   - Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/mgpai22_gori_tomography"` -> MUST `PASS`.
4. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/mgpai22_gori_tomography_receipt.txt`:
   - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
   - `GORI2_VERDICT=...` (exact Gale/tight-frame core + any gap/sharpness finding),
   - `GORI7_VERDICT=...` (exact dim-3/4 Pfaffian/Gale/Plücker core + any gap/sharpness finding),
   - `CROSS_PILLAR_OPERATOR=...` (exact typed operator shared with Gram/tight-frame/Plücker geometry),
   - `LEAN_TARGET=...` (exact Pure-`Init` Lean `v4.36.0` theorem list ready to formalize!),
   - `VERDICT=N0|N1|N2_CANDIDATE`.
