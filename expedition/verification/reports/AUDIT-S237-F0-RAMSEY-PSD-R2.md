# R2 Audit Report: `track-s237-f0-ramsey-psd`

- **Track:** `track-s237-f0-ramsey-psd` (`f0-ramsey-psd-s237`)
- **Audit Scope:** CPU-only blinded 2-CLI R2 sign-off on read-only snapshot (`$HOME/.cache/aletheia-snaps/s237_r2_audit/`, 16 files, 2,179 lines) plus live track verification (`3x python3 -I verify_s237_f0_ramsey_psd.py --check`, `3x python3 -I test_s237_f0_ramsey_psd.py`, `aletheia audit-check`).
- **Overall Verdict:** **PASS** (`0` Critical, `0` High, `0` Medium, `4` Low). All `11` R1 findings (`M1..M5`, `L1..L6`) are **CLOSED**. Both independent blinded reviewers completed full-file audits with `0` Critical, `0` High, and `0` Medium defects (`0` Low in Reviewer 1; `4` Low hardening/spec-completeness items in Reviewer 2). Note: Ramsey replay operates in `cached_snapshot` mode when `$HOME/.cache/s237-ramsey-ref` is absent, and unconditional `R(5,6) <= 81` / `R(6,6) <= 144` bounds remain conditional on external McKay `.g6` census completeness (`CensusBoundary.lean` Theorem 4).

## 1. Automated & Deterministic Verification Results
- **`python3 -I verify_s237_f0_ramsey_psd.py --check` (3x):** `PASS` (`[PASS] S237 --check verified (live_lean)`, `RC=0` on all 3 runs; no `__pycache__` created).
- **`python3 -I test_s237_f0_ramsey_psd.py` (3x):** `PASS` (`Ran 7 tests in 0.001s`, `OK`, `RC=0` on all 3 runs).
- **`aletheia audit-check` (live track, `--safety-scan --include-host-hygiene --lean-audit --strict-ancestors`):** `PASS` (`16` files scanned, `4` `.py`, `3` `.json`, `6` `.lean`, `0` CRLF, `0` pycache, `0` leaks, `0` syntax errors, `0` bare asserts, `0` lean findings, `0` ancestor permission findings, `0` safety findings).
- **Blinded 2-CLI Coverage:** Reviewer 1 (`RC=0`, `0C / 0H / 0M / 0L`) and Reviewer 2 (`RC=0`, `0C / 0H / 0M / 4L`) both read all 16 files in full and confirmed closure of all 11 R1 items.

## 2. R1 Findings Closure (`11 / 11 CLOSED`)
| ID | R1 Summary | Status | Verification Evidence |
|---|---|---|---|
| **M1** | `lean/.lake/` binary artifacts fail `aletheia audit-check` | **CLOSED** | Live track has 16 files only (`.lake/` and `__pycache__/` absent); `audit_track_hygiene` (`verify_s237_f0_ramsey_psd.py:142-151`) and `aletheia audit-check` both pass. |
| **M2** | `verify_s237_f0_ramsey_psd.py` creates `__pycache__` under `python3 -I` | **CLOSED** | `sys.dont_write_bytecode = True` set before local imports in `verify_s237_f0_ramsey_psd.py:33` and `test_s237_f0_ramsey_psd.py:12`; `3x python3 -I` passes cleanly. |
| **M3** | Fail-open Ramsey replay when external cache absent | **CLOSED** | `build_verdict` fails closed (`FAIL_NO_RAMSEY_CACHE` / `FAIL_NO_RAMSEY_AUDIT`) when live cache is missing without snapshot; snapshot path enforces `_validate_ramsey_snapshot` (`verify_s237_f0_ramsey_psd.py:349-405`) and labels `cached_snapshot`. |
| **M4** | Partial core-vs-oracle parity check | **CLOSED** | `PARITY_KEYS` (`verify_s237_f0_ramsey_psd.py:318-329`) and `_assert_core_oracle_parity` (`:333-346`) enforce exact type-and-value parity across all 10 fields (`theorem`, `n_vars`, `n_eq`, `n_le`, `n_blocks`, `dd_blocks`, `ldlt_blocks`, `rhs`, `upper`, `gap`). |
| **M5** | `R(5,6)<=81` / `R(6,6)<=144` framing risk | **CLOSED** | `STAGE1_REPORT.md:10-18` explicitly frames claims as `dual-gap > 0` in `cached_snapshot` mode conditional on external McKay `.g6` census completeness (`CensusBoundary.lean` Theorem 4). |
| **L1** | Module list omits `Challenge.lean` | **CLOSED** | `LEAN_MODULES` (`verify_s237_f0_ramsey_psd.py:53-59`) and `STAGE1_VERDICT.json:20-26` include `Challenge.lean`. |
| **L2** | Hardcoded `classical_choice_count: 0` | **CLOSED** | `classical_choice_count` is computed from parsed `#print axioms` output (`verify_s237_f0_ramsey_psd.py:307`). |
| **L3** | Missing `n_vars >= 1` guard | **CLOSED** | `n_vars >= 1` enforced in `s237_psd_cert_core.py:243` and `oracle_s237_independent.py:53` (plus `dim >= 1` in matrix checks). |
| **L4** | Unchecked floor division in Bareiss | **CLOSED** | `exact_div_int` (`s237_psd_cert_core.py:179-183`) asserts `den != 0` and `num % den == 0` (`FAIL_BAREISS_NONEXACT_DIV`). |
| **L5** | Unlinked `Challenge.lean` specs | **CLOSED** | `run_live_lean_check` (`verify_s237_f0_ramsey_psd.py:240-276`) builds and axiom-checks 4 `bridge_*_spec` theorems linking all 4 `Challenge.lean` specs (`challenge_bridges_verified: 4`). |
| **L6** | Stale test comment (`gap=3/4` vs `1/4`) | **CLOSED** | `test_s237_f0_ramsey_psd.py:262-264` updated to `gap=1/4`, matching `rhs=19/4`, `upper=9/2`. |

## 3. R2 Findings (`0C / 0H / 0M / 4L`)

### Critical (0) / High (0) / Medium (0)
None.

### Low (4)
1. **L1 (R2) — `farkasInfeasibleSpec` quantifier formulation (`lean/S237/Challenge.lean:38-39`):** Defines `(∀ x : Int, rhs ≤ a * x ∧ a * x ≤ upper) → False` (equivalent to `∃ x, ¬(...)`) rather than `¬∃ x, rhs ≤ a * x ∧ a * x ≤ upper`. The `bridge_farkas_spec` theorem is valid, and actual Farkas soundness rests on `DualSoundness.theorem3_farkas_infeasible` (which is exact).
2. **L2 (R2) — Large integer bounds on loop/shift sizes (`s237_psd_cert_core.py:100, 242-247, 322`):** `n_vars`, `n_eq`, `n_le`, `n_blocks`, and `bits` are bounded only by the 4096-digit token limit before driving `range()` loops and `zi << shift2` (fail-closed availability/DoS surface only; no false accept).
3. **L3 (R2) — `ast.BinOp` `ast.Pow` not in AST ban list (`verify_s237_f0_ramsey_psd.py:130-133`):** `audit_pure_q_ast` bans `ast.Div` and `AugAssign` `Div`/`Pow`, plus `pow` in `BANNED_NAMES`, but does not explicitly ban `ast.BinOp` with `ast.Pow` (e.g., `2 ** -1` producing `float`). Latent only; `core` and `oracle` use only `<<` and `//`.
4. **L4 (R2) — SDP block isolation vs box-inequality coupling (`s237_psd_cert_core.py:312-348`):** PSD blocks are verified in isolation without checking that they certify `sdp_row · x + f0 >= 0` over the variable box (a format-level invariant of `RAMSEY_DUAL_V1`; pure `EQ_ROWS`/`LE_ROWS` linear Farkas verification is independently sound).

## 4. Verified Artifact SHA-256 Hashes (Live Track)
- `STAGE1_VERDICT.json`: `2877a056c7fa6d6287f635fb5bbfa42182931f73b5c7647511cafebedeadf8ff`
- `STAGE1_REPORT.md`: `9129514bafca855e4060adf0239b3670f7f03588147581e2d7b9cd16e0a00d3f`
- `verify_s237_f0_ramsey_psd.py`: `b34b1ae2b477da685b884955ee12fb81b588af3f9acc2a18f0624ed175a4f342`
- `s237_psd_cert_core.py`: `ab911713ff08891e329236102da709bf42336de1cf94bbe669af2861578465c0`
- `oracle_s237_independent.py`: `47a3e83b59bd880a0aa4ca11ff83122068373cb9b0c4e7a0584574af5755b11e`
- `test_s237_f0_ramsey_psd.py`: `834292827f206ae678b308accc396627cb182b45d0fa5fa4f7fa1102199660db`
