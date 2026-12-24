Perform a fast, surgical BLINDED verification check of ONLY the 3 items (`B4`, `N1`, `N2`) that separated **AlphaXiv Paper v3** from `PASS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_BALA_ATY_V3.md`, now updated to **v3.1** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/`.

TARGET RUNTIME: <= 2 MINUTES (DO NOT RE-AUDIT ALREADY-PASSED SECTIONS!):
1. Read `references.bib`, `METADATA.json`, and grep/read ONLY the lines around `B4` (citations for `1201.6195` / `1612.06386` / Osburn–Sahu / replacement entry), `N1` (`poisson` constant-mode numerator identity scope), and `N2` (inert-prime staircase per-step prime sets) in BOTH `paper.tex` and `paper.md`.
2. Confirm that:
   - `B4` is completely fixed (exact arXiv IDs/titles/authors match real papers, `0` misattributed arXiv IDs, `cite` keys match `references.bib` in `paper.tex` and `paper.md`).
   - `N1` and `N2` are cleanly closed in BOTH `paper.tex` and `paper.md`.
   - `METADATA.json` shows `v3.1`, author `Ahraz Arifuddin`, `0` host paths, `0` internal IDs, `0` AI vendor/model/CLI names.
3. Write the concise blinded sign-off addendum `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_ALPHAXIV_BALA_ATY_V3_1.md` (`0` AI model/vendor/CLI names, `0` host paths) with explicit Verdict (`PASS` or `FAIL`) AND write a compact (`<= 8` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/blind_audit_paper_v31_receipt.txt`.
