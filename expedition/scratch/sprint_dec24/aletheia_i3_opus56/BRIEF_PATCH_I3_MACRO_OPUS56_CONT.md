# Continuation: Finish Verification & Report for `MacroGeneratedClaim` Patch in Aletheia `I3`

The previous `claude-opus-5-6` run on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/BRIEF_PATCH_I3_MACRO_OPUS56.md` timed out at 1200s while already executing unit tests (`Ran 46 tests ... OK`, `Ran 37 tests ... OK`) after editing the code in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` and populating `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/macro_patch_verify/`.

## Immediate Continuation Checklist (Do NOT Redo Completed Edits Unless a Test Fails!)
1. Inspect current changes in `aletheia/hypothesis_witness.py`, `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, `tests/test_hypothesis_witness_i3.py`, `tests/test_claims_lock_r5.py` and what is already in `macro_patch_verify/`.
2. Ensure ALL required regression tests from `BRIEF_PATCH_I3_MACRO_OPUS56.md` are present and passing (macro vacuous, private macro vacuous, macro inner premises, `elab`/`addDecl` vacuous, name-spoof `.eq_1`/`._proof_1` control, honest macro theorem, `source` mode rejecting `macro`/`macro_rules`/`elab`/`syntax` with `I3_UNDECIDED`).
3. Run ALL mandatory verification gates under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, wrapping every Lean/lake invocation with `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`:
   - R4 3/3 unit test parity (`-I -B`, `-I -O -B`, `-I -B -W error`),
   - Real Lean 4.36.0 E2E I3 suite (`-I -B` and `-I -O -B`, 0 skipped; split into fast batches if helpful inside 1 guard slot),
   - `planted-faults` (`source` and `lean`),
   - Re-test Round-2 `MacroGeneratedClaim` probe on a copy in `macro_patch_verify/` (READ-ONLY on `reaudit_hy4/`!),
   - Zero-false-positive regression on `EntropicMadelung` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/`, READ-ONLY — write any temp lock to `macro_patch_verify/` if needed, never modify `lean4_pr101/`!).
4. Remove any `__pycache__` in `publish/` (`find [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish -name __pycache__ | wc -l` == 0), confirm no unrelated files modified, do NOT commit or push.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_I3_MACRO_PATCH_REPORT.md` starting with `# VERDICT: PASS_I3_MACRO_CLOSED` (or `# VERDICT: BLOCKED` with exact cause) with full test matrix, file SHAs, and honest Law-4 limits.
