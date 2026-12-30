# VERDICT: PASS
(one wording caveat: on Lean 4.36.0, native_decide rests on `<decl>._native.native_decide.ax_1_1`, not `Lean.ofReduceBool`; see I2)

## I1: post_compaction_reanchor.py + crystal_formula_check.py (live, 2026-12-28)
- Live crystal is 32,748 B. `_build_crystal_reanchor_slice` output: `slot4_present=True slot5_present=True lpi_present=True slice_bytes=2877` (<=2900). The ledger rows are the tail ones (LPI-419/418/411).
- `p95_ms=0.563` (function, 20 runs, nearest rank, max 1.207). Full hook subprocess `python3 -I -B post_compaction_reanchor.py` with a CHECKPOINT transcript: rc=0, empty stderr, same 2877 B slice, `p95=32.55 ms`, median 29.52 ms (20 runs).
- test_reanchor_i1.py, 13 tests: `-I -B` rc=0, `-I -O -B` rc=0, `-I -B -W error` rc=0.
- `--self-test` on both scripts, 3 modes: rc=0/0/0. py_compile 3 modes: rc=0/0/0.
- crystal_formula_check.py `--expedition ~/Projects/expedition`, 3 modes: rc=0/0/0, 4 crystals ok. size_status: coordinator_crystal 32748 B `SIZE_OVER_24KB` (WARN), kaizen-core 28672 B `SIZE_OVER_24KB` (WARN), the other two OK. `--strict-size` gives rc=1, as designed.
- `agy plugin validate ~/.gemini/config/plugins/aletheia-research --strict --json`: rc=0, `findings: []` (0 errors, 0 warnings). Without `--strict`: rc=0.

## I2: aletheia-s168-velocity-engine claims-lock planted-faults
- native_decide (real Lean 4.36.0 on lean_probe, `verify --axioms`): FAIL rc=1, codes `[NONSTANDARD_AXIOM, UNLOCKED_DECLARATION]`. Both the source scan (`LEAN4_NATIVE_DECIDE`) and `#print axioms` (`aletheia_planted_native._native.native_decide.ax_1_1`) report NONSTANDARD_AXIOM. With the plant reverted, verify gives rc=0.
- export_mutation (real `leanexport` + `nanoda_bin` from the v4.36.0 toolchain): FAILS_AS_EXPECTED, `SECONDARY_KERNEL_REFUSED`, "nanoda exit 101 (line 707: natVal 2 -> 3): assertion failed: self.def_eq(u, v)". Line 707 is the `m = 2` literal in Probe.weak_target's own type. The control (unmutated export) was accepted.
- `claims-lock planted-faults lean_probe/Probe --json`: rc=0, PASS, `caught 6/6`, `skipped []`, `multi_kernel_claim ALLOWED`, source tree unchanged.
- SKIP path (unit tests with fake tools): a missing nanoda/leanexport or a stale build gives SKIP. SKIP is left out of the total and never counted as a pass. The faked control-refused, not-caught, no-natVal and export-failed cases give WRONG_REASON / NOT_CAUGHT / NOT_PLANTED, never PASS.
- tests.test_claims_lock_r5 (unittest, PYTHONPATH): 37/37 OK in `-B`, `-O -B`, `-B -W error`.
- tests/run_all.py (CI entry point): 322 run, 0 failures, 0 errors, mutation self-check 13/13 killed, self-audit passed, in `-I -B`, `-I -O -B` and `-I -B -W error` (rc=0 x3; the JSON is byte-identical across modes).
- py_compile on claims_lock.py, test_claims_lock_r5.py, test_aletheia_cli.py: rc=0 in all 3 modes. (pytest is not installed, so unittest was used.)

## Files
- Edited by this task (previous pass; this pass changed no code):
  - `~/.gemini/config/plugins/aletheia-research/scripts/post_compaction_reanchor.py` (+218/-45 vs backup)
  - `~/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (+41/-3 vs backup)
  - `aletheia-s168-velocity-engine/aletheia/claims_lock.py` (152 lines changed, +/-, vs HEAD; was clean before)
  - `aletheia-s168-velocity-engine/tests/test_claims_lock_r5.py` (103 lines changed, +/-, vs HEAD; was clean before)
  - New in scratch: test_reanchor_i1.py, planted_faults_probe.json, probe.claims.lock.json, lean_probe/, backups/
- Not touched: `tests/test_aletheia_cli.py` is pre-existing dirt; its diff is byte-identical to backups/velocity_preexisting.diff. The I2 tests live in test_claims_lock_r5.py.
- Pre-existing dirty files, untouched: aletheia/{__init__,audit_check,claim_witness,cli,diagnose,flow_audit,magnetic_field_v21,zone_b_fuzzer}.py, tests/{test_aletheia_cli,test_continual_toroid_flow_r5,test_v21_claim_witness,test_v21_magnetic_field,test_v21_zone_b_fuzzer}.py, plus 5 untracked (law2b_rescue_guard, sop12_guard, 3 tests).
- Cleanup: the killed previous run had left `native_decide` planted in lean_probe/Probe/Core.lean. It is restored and identical to the original. `git status --porcelain --ignored` in the engine is the same before and after the test runs (0 `__pycache__`). The plugin `scripts/__pycache__` holds only pyc files from Dec 25-26, all older than this task.
