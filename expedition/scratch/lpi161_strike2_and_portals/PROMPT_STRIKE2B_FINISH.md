Finish Strike 2B (`continuum_resurrections`) from the already-written exact-rational verifiers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/continuum_resurrections/`:
- `verify_fb01_krawczyk_cert.py`
- `verify_fb03_matrix_diffusion.py`

DO NOT rewrite from scratch unless a script has a bug or bare `assert`.
Steps (fast, complete in <= 150s):
1. Check `verify_fb01_krawczyk_cert.py` and `verify_fb03_matrix_diffusion.py` for zero bare `assert`s (use explicit `if ...: raise RuntimeError(...)`).
2. Run BOTH scripts under full 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and capture their exact outputs and exit codes (`0/0/0`).
3. If either script uncovers an unexpected obstruction/surprise (e.g., fold at 16/3, singular fixed-load Jacobian, failure of scalar diffusion, etc.), apply the SOP-25 x SOP-27 4-Test False-Bedrock Sieve (`T1` prototype/bug, `T2` basis/metric/rep swap, `T3` dual/quotient/pseudo-arclength/inversion flip, `T4` explicit true-bedrock certificate) and record it honestly.
4. Compute exact SHA-256 hashes of both scripts and check `FB-01` and `FB-03` verdicts (`RESURRECTED_EXACT`, `PARTIAL/REPAIRED`, or `TRUE_BEDROCK_CONFIRMED`).
5. Write BOTH deliverables IMMEDIATELY:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/continuum_resurrections/SUMMARY_STRIKE2B_CONTINUUM.md` (**STRICTLY <= 30 lines**: verbatim exact formulae, exact rational numbers, 3x R4 exit codes, SHA-256s, verdicts, exact target repo PR readiness for `Foundation-0/continuum` or `math0`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/continuum_resurrections/REPORT_STRIKE2B_CONTINUUM.md` (complete self-contained report: exact theorem statements, exact rational Krawczyk contraction box & fold repair, sharp matrix/cross-diffusion Turing theorem with matched controls & negative controls, 3x R4 receipts, SOP-25/27 4-test sieve).
   - Also write a 5-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/continuum_resurrections/receipt.txt`.
