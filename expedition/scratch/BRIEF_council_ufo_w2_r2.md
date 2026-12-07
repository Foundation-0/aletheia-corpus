# Mission: Cross-Architecture Blinded External CLI R2 Audit of `EXP-UFO-GAUGE-RANK-STEELMAN` (`studies/ufo_gauge_rank_steelman/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 was run by `qwen (qwen4-max)` (`FAIL P0=0 | P1=1 | P2=6`), and all `7/7` findings have been fixed (`SHA256SUMS=bcf7e7fcafca4e51d6188d47ca6eee3f4daebe48a25da812944a4826efb1b1c4`).
Run an independent **cross-architecture blinded R2 audit** via **`scripts/ext_worker_run.py`** using **`hermes`** (`tencent/hy4`, flat-rate Tier-1 sub, `$0` cloud credits; fallback `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**!).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ufo_steelman_audit/r2/` (`chmod -R u+w` any prior dir first; include all study files cleanly — zero weights/secrets).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1 or prior fixes, ZERO hints to pass!):
   - Audit all `16 × 8 = 128` raw H100 runs, `PREREGISTRATION.json`, `MODAL_SPEND_RECEIPT.json` (`ACTIVE_CONTAINERS=0`), `verify_ufo_steelman.py`, `test_ufo_steelman.py`, `exact_operators.py`, `ufo_steelman_engine.py`, `modal_sweep.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `UPSTREAM_PR_DRAFT.md`, `SHA256SUMS`.
   - Verify common-horizon censoring (`H_common=min(H_a, H_b)`), fail-closed `HORIZON_MISMATCH_IMPUTATION`, paired Wilcoxon/sign + MWU for `XT-06`, honest `FALSIFIED` (`XT-04`) / `PARTIAL` (`XT-06`) / exploratory `XT-05` scoping, `UPSTREAM_PR_DRAFT.md` mathematical/notation accuracy & zero internal IDs/leaks, `19` R5 negative controls, zero bare asserts.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Independently run host verification gates (`--cpu-selftest`, `3x -I` bit-identical on `verify_ufo_steelman.py --check` & `test_ufo_steelman.py`, `mutate --guards require`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R2 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_UFO_STEELMAN_R2.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ufo_steelman_audit/r2/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Modal calls / ZERO GPU.** **ZERO edits** to `studies/ufo_gauge_rank_steelman/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
