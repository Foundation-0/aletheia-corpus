You are an independent read-only adversarial scientific and engineering auditor reviewing a self-contained research study submission before merge.

Constraints:
- You have ONLY `read_file` enabled (no shell, no write tools). Issue parallel `read_file` calls in batches to inspect all files efficiently within your turn and time budget.
- For large JSON/Python files, use line offsets and limits targeting the relevant sections (see the file manifest and JSON section index below) so you verify every critical number, receipt structure, and code path without truncation.
- Treat every claim in `STUDY.md` and every check in the verifier as guilty until proven exact against the raw receipts and source code.

Working directory contains the exact snapshot of the PR files:
1. `.github/workflows/inkling-2-mini-loop-rem-usws-ci.yml` (53 lines)
2. `studies/inkling-2-mini-loop-rem-usws/.gitignore` (9 lines)
3. `studies/inkling-2-mini-loop-rem-usws/SHA256SUMS` (14 lines)
4. `studies/inkling-2-mini-loop-rem-usws/STUDY.md` (120 lines)
5. `studies/inkling-2-mini-loop-rem-usws/check.sh` (58 lines)
6. `studies/inkling-2-mini-loop-rem-usws/preregistration.json` (143 lines)
7. `studies/inkling-2-mini-loop-rem-usws/python/verify_inkling2_receipts.py` (459 lines)
8. `studies/inkling-2-mini-loop-rem-usws/python/test_mutants.py` (318 lines)
9. `studies/inkling-2-mini-loop-rem-usws/python/run_b1_inkling2_loop_rem_usws.py` (2,602 lines)
10. `studies/inkling-2-mini-loop-rem-usws/python/run_b2_schmitt_pac_commandcode.py` (1,222 lines)
11. `studies/inkling-2-mini-loop-rem-usws/receipts/hf_job_execution_metadata.json` (141 lines)
12. `studies/inkling-2-mini-loop-rem-usws/receipts/hf_job_stdout.log` (94 lines)
13. `studies/inkling-2-mini-loop-rem-usws/receipts/stage_b1_0_baseline.json` (513 lines; top keys: L2 baseline_3pass_loop, L108 baseline_concise_gen, L293 baseline_dream_adv, L317 baseline_kld_ppl, L327 baseline_loop_trap_gen, L456 control_plane_breakdown, L463 datasets, L474 nvml_snapshot, L493 rem_extraction, L511-512 SHA-256 digests)
14. `studies/inkling-2-mini-loop-rem-usws/receipts/stage_b1_1_usws.json` (1,810 lines; top keys: L2 by_pass_summary, L54 cross_pass_hessian_shift, L147-170 aggregate counts/nvml, L171 per_step, L1805-1809 metadata/exact identities)
15. `studies/inkling-2-mini-loop-rem-usws/receipts/stage_b1_2_rem_ladder.json` (4,674 lines; top keys: L2 ablation_arms, L937-939 eps_star, L940 null_arms, L2346 nvml_snapshot, L2364 overdose_cliff_summary, L2374 rem_arms, L4672-4673 stage/timestamp)
16. `studies/inkling-2-mini-loop-rem-usws/receipts/stage_b1_3_zero_drift.json` (34 lines)
17. `studies/inkling-2-mini-loop-rem-usws/receipts/stage_b2_schmitt_pac.json` (4,063 lines; top keys: L2 baseline_items, L384 controller_params, L395 live_controller_items, L1479-1480 model_id/prereg_sha, L1481 replay_ablation_items, L4010-4062 status/summary/timestamp)

Audit Objectives:
1. **Exact Numerical & Gate Fidelity (Zero Transcription Drift)**:
   - Cross-check EVERY numeric value, table cell, ratio, percentage, parameter count, SHA-256 digest, NVML telemetry value, GPU spend number, and gate verdict in `STUDY.md` against `preregistration.json` and the five sealed JSON receipts + `hf_job_execution_metadata.json` + `hf_job_stdout.log`.
   - Recompute key derived ratios yourself (e.g., Gate 1 `p1_p2_over_null`, Gate 2 `mean_suppression`, KLD reduction ratios `3.80x`/`3.95x`, `6.07x` cal leak ratio, `5.5x` Gini ratio, Gate 3 `7.7709x` and `12.4924x`, Gate 4 relative stall reduction, token deltas, chatter reductions, `min_dwell_theorem = ceil((0.50-0.26)/0.20) = 2`, NVML `J/tok`, `tok/J`, `Wh`, spend totals, parameter shares like `92.7%` and `0.054%`).
   - Verify all 4 preregistered gates and the explicit `NO_GO` checkpoint release verdict against `preregistration.json`.
2. **Causal & Methodological Rigor**:
   - Gate 1 (`USWS FAIL`): Check whether the unstratified split-half diagnosis (16 WT2 + 12 chat-QA bisected at 14) is supported verbatim by `run_b1_inkling2_loop_rem_usws.py` and `stage_b1_1_usws.json`.
   - Gate 2 (`Control-Plane REM FAIL`): Verify the causal isolation claims — untouched `92.7%` experts (`3,072` matrices), router sign-flip between `rem_loop_controllers_only` / `rem_attn_plus_ctrl_no_router` vs `rem_full_eps_0p5`, `rem_loop_controllers_only` trap accuracy (`1/8 -> 3/8`) and concise accuracy (`8/12 -> 9/12`), and matched-null comparisons. Check for any subtle confounders, cherry-picking, or inconsistencies between `run_b1_inkling2_loop_rem_usws.py` and `STUDY.md`.
   - Gate 3 (`Overdose Cliff PASS`) & Gate 4 (`Schmitt-PAC PASS`): Verify exact implementation of the Schmitt-trigger + `1:r:r^2` PAC monitor in `run_b2_schmitt_pac_commandcode.py`, the exact preregistration hash chain, and whether the live token overhead vs KV-cache replay framing is fair and mathematically accurate.
3. **Verifier, Mutation Suite & CI Rigor**:
   - Inspect `verify_inkling2_receipts.py` line-by-line: Does it independently recompute checks from raw item/per-step arrays (e.g. using exact `Fraction`/`math.comb`) rather than trusting precomputed summary fields? Identify any gaps, tautologies, or unverified `STUDY.md` claims.
   - Inspect `test_mutants.py` line-by-line: Evaluate all 24 mutants (18 receipt/preregistration tamper + 6 AST verifier logic mutants). Check whether any mutant is weak, bypassed, or has operational bugs (such as read-only directory handling).
   - Inspect `check.sh`, `SHA256SUMS`, `.gitignore`, and `.github/workflows/inkling-2-mini-loop-rem-usws-ci.yml`: Verify zero bare `assert`s, 3-mode isolated parity (`-I -B`, `-I -O -B`, `-I -B -W error`), SHA pinning, least-privilege permissions, and completeness of `SHA256SUMS`.
4. **Hygiene, Leak Scan & Prose Audit**:
   - Check all inspected files for: secrets/API keys/tokens, personal host paths (e.g., `[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`), internal workflow/tracking IDs, assistant/tooling attribution leaks, or model weight files.
   - Evaluate `STUDY.md` prose quality: directness, precision, absence of hype/filler, honest negative-result framing, and consistent British/technical spelling.

Output format (be thorough, concrete, and cite exact `file:line` and exact numeric values):
- **VERDICT**: One of `PASS`, `PASS_WITH_NITS`, or `BLOCK`.
- **BLOCKERS** (if any; `None` if zero).
- **WARNINGS / NITS** (itemized with `file:line` and exact details).
- **GATE-BY-GATE & TABLE CELL VERIFICATION** (explicit reconciliation of Gates 1–4, Release Gate `NO_GO`, `STUDY.md` tables, NVML telemetry, cloud spend, and SHAs against raw receipts).
- **VERIFIER, MUTANTS & CI AUDIT** (strengths and any gaps found).
- **HYGIENE & PROSE AUDIT**.
