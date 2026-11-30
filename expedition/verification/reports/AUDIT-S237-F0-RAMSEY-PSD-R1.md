# R1 Audit Report: `track-s237-f0-ramsey-psd`

- **Track:** `track-s237-f0-ramsey-psd` (`f0-ramsey-psd-s237`)
- **Audit Scope:** CPU-only blinded audit on read-only snapshot (`s237_r1_audit`, excluding `.lake`/`__pycache__`) plus live track verification (`verify_s237_f0_ramsey_psd.py --check`, `test_s237_f0_ramsey_psd.py`, `aletheia audit-check`).
- **Overall Verdict:** **CONDITIONAL PASS** (`0` Critical, `0` High, `5` Medium, `6` Low). Core Lean 4.36.0 pure-`Init` proofs (`30` theorems, `<= {propext, Quot.sound}`, `0` `Classical.choice`) and exact-`int`/`Fraction` PSD/dual verifiers are mathematically sound; track-level hygiene (`lean/.lake/`, `sys.dont_write_bytecode`) and verifier replay/parity hardening are needed.

## 1. Automated & Deterministic Verification Results
- **`aletheia audit-check` (live track):** `FAIL` (`agent safety-surface findings: 0 findings, 0 skipped, 6 undecodable, 0 unreadable`) due to binary build artifacts inside `lean/.lake/`.
- **`aletheia audit-check` (clean snapshot, excl. `.lake`/`__pycache__`):** `PASS` (`16` files scanned, `4` `.py`, `3` `.json`, `6` `.lean`, `0` findings, `0` CRLF, `0` leaks).
- **`python3 -I verify_s237_f0_ramsey_psd.py --check` (3x):** `FAIL` (`VerifyError: FAIL_FORBIDDEN_ARTIFACT: oracle_s237_independent.cpython-314.pyc`) because importing local modules without `-B` writes `__pycache__/*.pyc` before `audit_track_hygiene()` runs. (Generated `__pycache__` was removed after inspection.)
- **`python3 -B -I verify_s237_f0_ramsey_psd.py --check` (3x):** `PASS` (`[PASS] S237 --check verified (live_lean)` on all 3 runs).
- **`python3 -I test_s237_f0_ramsey_psd.py` (3x):** `PASS` (`Ran 7 tests in 0.001s`, `OK` on all 3 runs).
- **Blinded CLI Coverage:** First blinded CLI completed full read-only audit (`0C / 0H / 3M / 6L`); second blinded CLI timed out at `600s` / `240s` (exit code `55`) without output; findings below integrate the completed CLI audit and direct full-file inspection.

## 2. Findings (C / H / M / L)

### Critical (0) / High (0)
None.

### Medium (5)
1. **M1 — `lean/.lake/` artifacts fail `aletheia audit-check` on live track:** `lean/.lake/` contains 6 binary files reported as `undecodable` by `aletheia audit-check` (`status=FAIL`). Clean snapshot without `.lake` passes.
2. **M2 — `verify_s237_f0_ramsey_psd.py` self-sabotages under `python3 -I` without `-B`:** `verify_s237_f0_ramsey_psd.py:34-35` imports `oracle_s237_independent` and `s237_psd_cert_core` without setting `sys.dont_write_bytecode = True`, creating `__pycache__/*.pyc` that immediately fails `audit_track_hygiene()` (`:150-151`).
3. **M3 — Fail-open Ramsey replay when external cache is absent:** `verify_s237_f0_ramsey_psd.py:411-415` (`build_verdict`) silently reuses `existing_ramsey` from `STAGE1_VERDICT.json` when `$HOME/.cache/s237-ramsey-ref` is missing, so `--check` copies forward `R(5,6)<=81` / `R(6,6)<=144` hashes and gaps without re-verifying `.dual.gz` files.
4. **M4 — Partial core-vs-oracle parity check:** `verify_s237_f0_ramsey_psd.py:295, 321` declares `core_oracle_exact_match: True` while comparing only `gap` (and `n_blocks` in the Ramsey path), omitting `theorem`, `n_vars`, `n_eq`, `n_le`, `dd_blocks`, and `ldlt_blocks`.
5. **M5 — `R(5,6)<=81` / `R(6,6)<=144` framing risk:** `STAGE1_REPORT.md:10-13` lists Ramsey bounds in the `Claim` column, whereas `verify_ramsey_dual_tokens` (`s237_psd_cert_core.py:216-354`) only verifies algebraic `RAMSEY_DUAL_V1` Farkas gaps (`gap > 0`). §3 honestly caveats McKay `.g6` census completeness (`CensusBoundary.lean` Theorem 4).

### Low (6)
1. **L1 — Module list omits `Challenge.lean`:** `verify_s237_f0_ramsey_psd.py:52-57` (`LEAN_MODULES`) and `STAGE1_VERDICT.json:20-25` list 4 modules, omitting `lean/S237/Challenge.lean` built by `globs = ["S237.*"]` (`lean/lakefile.toml:7`).
2. **L2 — Hardcoded `classical_choice_count: 0`:** `verify_s237_f0_ramsey_psd.py:274` hardcodes `0` instead of counting from `#print axioms` output (enforced via `FAIL_FORBIDDEN_AXIOM` at `:262-264`).
3. **L3 — Missing `n_vars >= 1` guard:** `s237_psd_cert_core.py:235` and `oracle_s237_independent.py:52` allow `n_vars = 0` with `rhs > 0`.
4. **L4 — Unchecked floor division in Bareiss:** `s237_psd_cert_core.py:211` uses `num // prev_piv` without asserting `num % prev_piv == 0`.
5. **L5 — Unlinked `Challenge.lean` specs:** `lean/S237/Challenge.lean:15-40` specs (`schur2Spec`, `schur3Spec`, `diagDomSpec`, `farkasInfeasibleSpec`) are not formally bridged by theorem to the 4 solution modules.
6. **L6 — Stale test comment:** `test_s237_f0_ramsey_psd.py:253` comment states `gap=3/4`; actual values yield `rhs=19/4`, `upper=9/2`, `gap=1/4` (`> 0` assertion is valid).

## 3. Verified Components & Artifact Hashes
- **Lean 4.36.0 (`30` theorems):** All 30 theorems in `lean/comparator.json` match declarations across `SchurBareiss.lean` (9), `DiagDom.lean` (13), `DualSoundness.lean` (5), `CensusBoundary.lean` (3); `NonVacuity` witnesses and obstruction theorems are genuine; live `lake build` (`RC=0`, `0` warnings) and `#print axioms` (`<= {propext, Quot.sound}`, `0` `Classical.choice`) verified via `-B -I`.
- **AST Allowlists & R5 Controls:** `audit_pure_q_ast` restricts `s237_psd_cert_core.py` to `{__future__, fractions, re}` and `oracle_s237_independent.py` to `{__future__, fractions}` with zero `ast.Div` or floats; all 26 R5 negative controls (`R5-01..R5-26`) and boundary passes in `test_s237_f0_ramsey_psd.py` are genuine.
- **PARITY & SHA-256:** `STAGE1_VERDICT.json` (`32d50b14396ed749fc2f13cf1709b3c48d173f271ee073d375190134f70f2121`), `STAGE1_REPORT.md` (`07d897e69aaf7ab6e326c7d18d83673fa76c429de1ea2e5f537acba4d48be7af`), `verify_s237_f0_ramsey_psd.py` (`f6a108fc47a5192c38afb1c3ff8d02378f2f019965f70ece009d13ba7e743633`), `s237_psd_cert_core.py` (`2b68080ad0085e3e0de0e06d9f59d607feb31362dbf9bba85cdc706a1c488996`), `oracle_s237_independent.py` (`abaa5336bd79cdeea4bb5dcd21b92a4f977059691a7b73e318d4672773c04f9f`), `test_s237_f0_ramsey_psd.py` (`07e35f17a8491688120d5755c50b56aa1886f90adfd7fe196d45de1ffb9e0391`).
