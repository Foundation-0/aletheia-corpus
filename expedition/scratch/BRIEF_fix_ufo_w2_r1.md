# Mission: Close ALL `7/7` R1 Audit Findings (`P1=1, P2=6`) in `EXP-UFO-GAUGE-RANK-STEELMAN` at `$0.00` Extra Modal Spend

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_UFO_STEELMAN_R1.md` (bounded slices `<=120L`) and close **EVERY SINGLE ONE** of `P1-1` + `P2-1..6` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/ufo_gauge_rank_steelman/` cleanly, honestly, and at **`$0.00` Modal spend** (preserve ALL `16 × 8 = 128` raw H100 run JSONs & `MODAL_SPEND_RECEIPT.json` verbatim!).

## Exact Closure Requirements
1. **Blocking `P1-1` (Common-Horizon Censoring Fix in `verify_ufo_steelman.py:306` & `UPSTREAM_PR_DRAFT.md:41`):**
   - NEVER compare censored steps-to-grok using mismatched horizons (`24,001` vs `96,001`)!
   - Enforce a strict **common-horizon rule** inside `verify_ufo_steelman.py`: when comparing any two arms with horizons `H_a, H_b`, censor BOTH arms at `H_common = min(H_a, H_b)` (`step > H_common` censored to `H_common + 1`), AND fail-closed (or assert explicit common-horizon censoring!) so mismatched-horizon imputation is impossible!
   - Add an R5 negative control proving that mismatched-horizon censoring is caught/rejected!
   - Recompute exact common-horizon MWU and Fisher p-values for `wd003_inter_attn_svd` vs `wd003_baseline` (honestly reporting `common-24k p = 0.200000`, and `inter_attn sched` vs `base` at common `24k` & `96k` accurately!) and update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `UPSTREAM_PR_DRAFT.md` with 100% honest numbers!
2. **All `6` P2 Findings (`P2-1..6` — verify exact lines in `AUDIT_UFO_STEELMAN_R1.md`):**
   - `UPSTREAM_PR_DRAFT.md`: fix `128 vs 16` gauge audit count, fix `L2` vs `||.||^2` notation, and verify zero internal IDs/host paths.
   - Fix `9314 vs 9312` / loss selftest discrepancy and `exact_operators:205` `u > 0` comment.
   - Fix `XT-06` p-value precision (`1.11e-7`, never rounded to `0.0`!) and use proper **paired** Wilcoxon / sign test alongside unpaired MWU (honestly reporting exact paired & unpaired p-values!).
   - Explicitly document the 1-step LR lag / 4k compile skip / `XT-05` cutoff scope honestly in `STAGE1_REPORT.md` & `UPSTREAM_PR_DRAFT.md`.
3. **Full Re-Verification (`$0` Modal, `0` Local GPU):**
   - Re-run `--cpu-selftest`, `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical on `verify_ufo_steelman.py --check` & `test_ufo_steelman.py`.
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100.0%`, `0` survivors!).
   - Re-run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/ufo_gauge_rank_steelman --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` findings!).
   - Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `UPSTREAM_PR_DRAFT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `100% OK`).

## Hard Rules
- **ZERO Modal calls ($0.00 spend), ZERO local GPU, ZERO Claude, ZERO edits to raw H100 results.**
- Keep context `<200K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `7/7` closure status, corrected common-horizon p-values, paired XT-06 p-value, mutate/3x-I/audit-check status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
