Task: Close ALL audit findings (1H / 5M / 7L from Peer A + 1M / 1L from Peer B) and achieve 100% R5 mutation kill rate on `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/`.

Read BOTH audit reports in full:
- `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R1-PEER-A.md`
- `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R1-PEER-B.md`
- `$HOME/Projects/expedition/scratch/MUTATE_S245.txt`

Required Fixes (do NOT weaken any Lean theorems — all 46 Lean theorems already passed mathematical & axiom verification!):
1. **Close High (Law-4 Novelty Honesty):** Update `STRIKE2_RECEIPT.md` (and any docstrings) to honestly tag the Berry-leakage associator and `PTKrein` Schur functor as **`N1`** (not `N2`), explicitly citing **Albert (1969)**, **Ostrowski's quotient formula**, **Yongge Tian (2004–2010)**, and **Anderson–Trapp** as prior art.
2. **Close ALL Mediums & Lows from Peer A and Peer B:**
   - Replace every weak/still-PSD or tautological R5 control in `verify_strike2.py` (`R5-1`, `R5-2`, `R5-3`, etc.) with **genuinely non-PSD / genuinely failing domain-valid witnesses** that hit the real verifiers (e.g., verify explicitly that `v^T M_bad v < 0` for a concrete integer witness `v`, and call the actual associator verifier on a genuinely range-violating/perturbed input!).
   - Scrub ALL raw unix home paths, `$HOME/...` paths, internal tracking IDs (`track-s245*`, `STRIKE-2`, etc.), and deliberation-style comments from `STRIKE2_RECEIPT.md` and `verify_strike2.py` (use clean relative paths like `KahlerSchurPTKrein/` and public mathematical titles!). Add clean `ATTRIBUTION.md` / MIT license notice.
   - Fix any remaining Medium/Low items cited in `AUDIT-S245-R1-PEER-A.md` (check every numbered bullet in `AUDIT-S245-R1-PEER-A.md`!).
3. **100% Mutation Kill Rate (`aletheia mutate --max-mutants 0`):**
   - Refactor `verify_strike2.py` cleanly if needed and write `test_strike2_r5.py` so `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_strike2.py --test-cmd "python3 -I -B test_strike2_r5.py" --max-mutants 0` achieves **100% kill rate (0 survivors)**!
4. **Full Verification Gate:**
   - Re-run `lake build` (0 warnings) & `lean VerifyAxioms.lean` (46/46 ONLY `[propext, Quot.sound]`).
   - Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_strike2.py` and `test_strike2_r5.py` (0 bare asserts, 0 floats, 0 `__pycache__`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check . --safety-scan --lean-audit --allow-project-import KahlerSchurPTKrein` (0 findings!).
5. Write a concise receipt (<=20 lines) to `$HOME/Projects/expedition/scratch/EXT_S245_R2_RECEIPT.md`.
