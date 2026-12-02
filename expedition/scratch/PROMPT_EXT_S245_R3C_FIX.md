Task: Fix the remaining 2 findings (1M, 1L) in `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R3-PEER-C.md` in `$HOME/Projects/expedition/track-s245-kahler-schur-ptkrein/`, without changing any Lean files.

Read `$HOME/Projects/expedition/verification/reports/AUDIT-S245-R3-PEER-C.md` lines 11-21.

Required surgical fixes:
1. **Finding 1 (Medium):**
   - In `verify_kahler_schur_ptkrein.py`:
     - In `check_herm_cholesky_dd_zi(M, L, D_diag, d_scale)`: check squareness (`all(len(row) == n for row in M)`) and call `check_gauss_int(entry)` on EVERY entry of `M` BEFORE calling `qi_is_hermitian(M)` (so rational `QI(Fraction(1, 2))` or non-`QI` / float entries raise `VerificationError`, never `AttributeError` or silent `True`!).
     - In `check_cholesky_dd_int(Z, L, D_diag, d_scale)`: enforce `len(row) == n` for every row of `Z` upfront (before checking symmetry/diagonal dominance), and `check_int` every entry of `Z`.
   - In `test_kahler_schur_ptkrein_r5.py`: add explicit refusal tests for `M=[[QI(Fraction(1, 2))]]` / `M=[["bad"]]` / `M=[[FLOAT_PROBE]]` / ragged `M` in `check_herm_cholesky_dd_zi`, and ragged/overlong `Z` rows in `check_cholesky_dd_int` (e.g. `[[2, 0], [0]]` and `[[2, 0, FLOAT_PROBE], [0, 2]]`)!
2. **Finding 2 (Low):**
   - In `VERIFICATION_RECEIPT.md` line 75 (and `verify_kahler_schur_ptkrein.py` docstring if needed), state accurately: "Within `verify_kahler_schur_ptkrein.py`, every `ok_*` predicate call is a direct argument of `require(...)` (the unit test suite `test_kahler_schur_ptkrein_r5.py` calls predicates via `expect`/`expect_refusal`)." Update §1 mutation count and §6 SHA-256 manifest in `VERIFICATION_RECEIPT.md` cleanly.

Re-verify ALL gates after edits:
- `lake build` (0 warnings) & `lake env lean VerifyAxioms.lean` (266/266)
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on both `verify_kahler_schur_ptkrein.py` and `test_kahler_schur_ptkrein_r5.py`
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_kahler_schur_ptkrein.py --test-cmd "python3 -I -B test_kahler_schur_ptkrein_r5.py" --max-mutants 0 --workers 4` -> **100% kill rate (0 survivors)**
- Clean copy `/tmp/check_s245_clean` (excluding `.lake` and `__pycache__`) passes `aletheia audit-check` (`--safety-scan --include-host-hygiene --lean-audit --allow-project-import KahlerSchurPTKrein`), then delete `/tmp/check_s245_clean`.
- Write <=8-line summary to `$HOME/Projects/expedition/scratch/EXT_S245_R3C_RECEIPT.md`.
