Task: Fix the 4 surgical findings (1M, 3L) in `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R3-PEER-C.md` in `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/`, without changing any Lean files or weakening any checks.

Read `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R3-PEER-C.md` lines 27-41.

Required surgical fixes:
1. **Finding 1 (Medium):** In `verify_kahler_schur_ptkrein.py`, `check_cholesky_dd_int` MUST call `check_int` on EVERY `L[i][k]` entry (even when `D_diag[k] == 0`), and `check_herm_cholesky_dd_zi` should likewise validate every `L[i][k]` entry with `QI` / exact-Gaussian-int validation if any entry isn't `QI` with exact integer parts! Add explicit refusal tests in `test_kahler_schur_ptkrein_r5.py` testing `check_cholesky_dd_int([[2]], [[Fraction(1)]], [0], 1)` and `float` in `L` (and `check_herm_cholesky_dd_zi`).
2. **Finding 2 (Low):** Remove dead `ok_true` from `verify_kahler_schur_ptkrein.py` (or replace with real predicate if needed), and ensure `ok_ldlt_exact` is either a non-`ok_` helper (`is_ldlt_exact`) or called directly inside `require(...)` at suite level so EVERY `ok_*` predicate is strictly called directly inside `require(...)` in a suite function and covered by `GATE_MANIFEST`!
3. **Finding 3 (Low):** In `rational_ldlt_cleared_int(M)`, enforce squareness and exact symmetry (`M[i][j] == M[j][i]`) upfront (raising `VerificationError` or failing closed — check whether `test_kahler_schur_ptkrein_r5.py` expects `VerificationError` via `require` and kill all mutants in `aletheia mutate`!), and add a symmetry-refusal test in `test_kahler_schur_ptkrein_r5.py`!
4. **Finding 4 (Low):** Update `VERIFICATION_RECEIPT.md` line 15 & §5 to note explicitly that `test_kahler_schur_ptkrein_r5.py` contains the single deliberate `FLOAT_PROBE` refusal-test input (zero float arithmetic anywhere in verification or tests), and update the exact SHA-256 manifest in `VERIFICATION_RECEIPT.md` §6!

Re-verify ALL gates after edits:
- `lake build` (0 warnings) & `lake env lean VerifyAxioms.lean` (266/266)
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on both `verify_kahler_schur_ptkrein.py` and `test_kahler_schur_ptkrein_r5.py`
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_kahler_schur_ptkrein.py --test-cmd "python3 -I -B test_kahler_schur_ptkrein_r5.py" --max-mutants 0 --workers 4` -> **100% kill rate (0 survivors)**
- Clean copy `/tmp/check_s245_clean` (excluding `.lake` and `__pycache__`) passes `aletheia audit-check` (`--safety-scan --include-host-hygiene --lean-audit --allow-project-import KahlerSchurPTKrein`), then remove `/tmp/check_s245_clean`
- Write <=10-line summary to `$HOME/Projects/expedition/scratch/EXT_S245_R3B_RECEIPT.md`.
