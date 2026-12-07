Finish Track S251 in `$HOME/Projects/expedition/track-s251-cortical-folding-quant/`:
- `exact_folding_oracle.py` ALREADY passed 3x `-I` (`EXACT_FOLDING_ORACLE: OK`) and `EXACT_OPERATORS_AND_PRIOR_ART.md` is written.
- Only `bench_cortical_folding_stage1.py` hit `[FAIL-CLOSED] O1 fused identity drift (seed 0)` at line 328 (likely a permutation axis or `P` vs `P^T` bug!).
Steps:
1. Diagnose and fix that bug cleanly (do NOT loosen tolerances — exact fused permutation identity must hold to `< 1e-10` in float64!).
2. Run `bench_cortical_folding_stage1.py` with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` and `-I -B -W error` until exit `0` with `0` warnings, producing `STAGE1_RESULTS.json` and `STAGE1_REPORT.md` with honest `PASS`/`PARTIAL`/`FALSIFIED` kill-gate verdicts.
3. Re-verify `exact_folding_oracle.py` (`3x -I`) and confirm zero bare `assert`s.
4. Write concise `<=14`-line receipt with exact numbers, kill-gate verdicts, SHA-256s, and honest `N0`/`N1` tag to `$HOME/Projects/expedition/scratch/EXT_S251_CORTICAL_FOLDING_RECEIPT.md`.
