# PR `#42` Reconciliation Update Note (`Moissanite-Labs/weft-loom#42`)

## Updated PR Title

`Study: Repair-Signal Post-Treatment Mediation & Compute Crossover (PR #38) & Exact Null-Law/Schur Audits`

## Concise PR Comment / Summary of Follow-Up Commit (Reconciling PR `#38` `outside-check-pr42/CHECK.md`)

Follow-up commit addressing all three items we accepted from `@orda-aska`'s two-pass review in `Moissanite-Labs/weft-loom#38` (`outside-check-pr42/CHECK.md @ 8403ad70`):

1. **Replaced the "Simpson's paradox" framing with post-treatment mediation via open-reasoning escapes + compute-budget crossover (`README.md`, `probe_s1_repair_signal_two_channel.py`, `probe_s1_repair_signal_results.json`):**
   - `probe_s1_repair_signal_two_channel.py` now explicitly computes and checks the exact stratum pass-rate differences on Qwen Tier S: `56/86 - 44/67 = -16/2881` (no-escape), `13/14 - 1 = -1/14` (after-escape), and `69/100 - 77/100 = -2/25` (overall), confirming `simpson_paradox_holds: false` (`D >= C` in both strata and overall).
   - Explicitly computes and pins the `66`-instance observed never-escaper principal stratum (`44/66` vs `43/66`, `3 vs 2`, exact one-sided `p = 1/2`), credits PR `#38`'s `7/9` lenient-parse R2 finding (`C 5 vs D 14` any-format), and reports the two-sided `p = 235/4096 = 0.0574` for unbounded `D > C` (`11 vs 3`, opposite to the registered direction).
2. **Fixed both script/prose items from `CHECK.md` (`L84` & `L86`):**
   - Separated the observed `s_t30_cd == 12` output pin from genuine synthetic controls (`synthetic_mediation_controls()` + new `test_probe_s1_controls.py` feeding synthetic identical, constant-compute, planted-gap, and crossover trajectories).
   - Computed both per-arm readable $\ell_1$ improvement rates (`44/65 = 67.7%` vs `30/45 = 66.7%` on S; `34/86 = 39.5%` vs `22/70 = 31.4%` on M) and the exact shared both-readable subset rates (`30/45 = 66.7%` vs `30/45 = 66.7%`, `3 vs 4` on S; `29/69 = 42.0%` vs `21/69 = 30.4%`, `13 vs 6` on M) directly inside `probe_s1_repair_signal_two_channel.py` and distinguished them clearly in `README.md`.
3. **Verification:**
   - 4-mode isolated `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`) verified bit-identical on `probe_s1_repair_signal_results.json` (`sha256: 8ea47a5d5e79e95aaaee9ac585c95dc9f8a03e4ed7e0e10a151d1058e161c433`), unchanged `probe_s3_weft_nullspace_results.json` (`c3fe222f...`), and `test_probe_s1_controls.py` (`3/3 OK`).
   - `scripts/check_index.py` passes (`34 records and 16 notes indexed`); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` bare asserts, `0` leaks, `0` safety findings); `0` `.github/workflows/` diffs.

> Automated follow-up by agentic team with human oversight.
