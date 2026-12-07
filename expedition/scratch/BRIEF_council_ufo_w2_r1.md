# Mission: Blinded External CLI R1 Audit of `EXP-UFO-GAUGE-RANK-STEELMAN` (`studies/ufo_gauge_rank_steelman/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
Run an independent, adversarial, blinded R1 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/ufo_gauge_rank_steelman/` via **`scripts/ext_worker_run.py`** using **`qwen`** (`qwen4-max`, `--max-session-turns 40 --max-wall-time 1200`; fallback `vibe` `mistral-large-4-0`; **ZERO Claude `H4`**, `$0` cloud spend).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ufo_steelman_audit/r1/` (`chmod -R u+w` any prior dir first; include all `.py`, `.json`, `.md`, `SHA256SUMS`, results JSONs cleanly — zero weights/secrets).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO hints to pass!):
   - Instruct the auditor to read snapshot files in `<=500L` slices and audit:
     - All `16 × 8 = 128` live GPU runs (`WD=0.03` & `WD=0.00` across `base`, `inter_attn sched`, `updates0`, `updates1`, `svd`, `intra_mlp` + `XT-04/05/06`), checking exact Fisher/Mann-Whitney p-values, seed parity, zero cherry-picking, and honest `FALSIFIED` (`XT-04`) / `PARTIAL` (`XT-06`) / `XT-05` (`GaugeShadow` `0.8262` full vs `0.7649 vs 0.5892` pre-80% AUROC) verdicts.
     - `verify_ufo_steelman.py`, `test_ufo_steelman.py`, `ufo_steelman_engine.py`, `modal_sweep.py`, `PREREGISTRATION.json`, `MODAL_SPEND_RECEIPT.json` (`ACTIVE_CONTAINERS=0`), `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `UPSTREAM_PR_DRAFT.md`, `SHA256SUMS`.
     - Check zero bare `assert`s, strict JSON, dynamic kill gates, non-tautological R5 controls, zero internal IDs/host paths/secrets in `UPSTREAM_PR_DRAFT.md`, and exact reconciliation between raw per-run logs and reported aggregates.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Also independently run host verification gates (`3x -I` bit-identical on `verify_ufo_steelman.py` + `test_ufo_steelman.py`, `mutate --guards require`, `audit-check --safety-scan --include-host-hygiene --strict-ancestors`, `sha256sum -c SHA256SUMS`).
4. Write the full verbatim R1 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_UFO_STEELMAN_R1.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ufo_steelman_audit/r1/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **ZERO Claude (`H4`). ZERO Modal calls / ZERO GPU.** **ZERO edits** to `studies/ufo_gauge_rank_steelman/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
