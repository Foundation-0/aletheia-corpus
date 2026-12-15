Complete two fast, surgical tasks (~2 minutes total):

TASK A — Fix the FINAL 1 blocking (`B4`) + 2 minor (`N1`, `N2`) items in **AlphaXiv Paper v3 → v3.1** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/`):
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_BALA_ATY_V3.md` to get the exact lines for `B4`, `N1`, and `N2`.
2. **Fix `B4` (Bibliography verification — ZERO guessing from memory!):**
   - Query `https://export.arxiv.org/api/query?id_list=1201.6195,1612.06386` (and search `export.arxiv.org/api/query?search_query=...` for the exact intended author/paper titles!) via Python `urllib.request` to confirm the exact verified arXiv IDs, titles, authors, and publication years of the two affected bibliography entries!
   - Replace/correct BOTH entries in `references.bib`, `paper.tex`, and `paper.md` so EVERY single citation and arXiv ID resolves 100% accurately to the actual paper cited (if an entry was a misplaced arXiv ID, replace it with the live-verified citation or remove the wrong arXiv ID and cite the verified journal/preprint accurately!).
3. **Fix `N1` & `N2` in BOTH `paper.tex` and `paper.md`:**
   - `N1`: Explicitly name `CmAsdCore.lean`'s `poisson` declaration as verifying the constant-mode numerator identity over `Nat` ($A^2 + 2y^2 = 4yA + 1 + y^4$), distinguishing it from the full formal-series $PF = -4y$ bridge.
   - `N2`: Clarify the inert-prime staircase verification sets explicitly per step ($p \in \{5, 11, 17, 23\}$ for $s=3$, $p \in \{7, 11, 19, 23\}$ for $s=4$, and $p \in \{5, 11, 17\}$ for $s=6$) so readers never misread them as a Cartesian product.
4. Keep `paper.tex`, `paper.md`, `references.bib`, and `METADATA.json` (`version: "v3.1"`, author `Ahraz Arifuddin`) 100% consistent, `apros` clean, `0` internal IDs, `0` host paths; run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper` -> `PASS`.

TASK B — Summarize Vector 4 Wilkinson Cliffs Receipt (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs_receipt.txt`):
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs/FINDINGS.md` (`158` lines) and `verification.log` (`14` lines) — do NOT edit any file inside `vector4_wilkinson_cliffs/`!
- Write a super-crisp (`<= 16` lines) numeric receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_cliffs_receipt.txt` capturing the exact headline findings, counts, cliff widths, and verdicts for Experiment 1 (IEEE 14/30-bus AC power flow), Experiment 2 (Kuramoto swing Hessians), Experiment 3 (Orbital conjunction ellipsoids + LAPACK `dsyevd`/`dpotrf`), and the exact shift-vs-abstaining-sign-test verdict!

Write a compact (`<= 14` lines) completion receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/paperv31_and_v4_receipt.txt` confirming live-verified arXiv URLs/titles for `B4`, `N1`/`N2` closure, `audit-check PASS`, and that `vector4_wilkinson_cliffs_receipt.txt` was written.
