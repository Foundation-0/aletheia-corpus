# Forensic SOP-25 Diagnosis & Honest PR Publication: Symmetric-Cancellation Provenance-Graph Adjudicator (Phase 2 GPU Study)

## Mission
You are working in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra72_symcancel_adjudicator/` (CPU-only: `CUDA_VISIBLE_DEVICES=""`).

Phase 2 GPU execution (`src/guard72.sh --gpu`) just completed cleanly (`RC=0`, `5m29s`, `PASS CPU replay cec92dfb796b01c8`, `10/10` `phase2/SHA256SUMS.txt` OK, clean GPU teardown `2 MiB`) with a **scientifically decisive `PARTIAL_FAIL_KG3`** outcome (`KG-1=true, KG-2=true, KG-3=false, KG-4=true`):
- **`KG-2 PASS`:** `S2-PAIRWISE-ANTISYM` achieved **`72/72` (`100.0%`) isolated** (`36/36` flips, `0` decoys, **`0` order flips**) and **`50/72` (`69.44%`) end-to-end** (`25` correct flips, `0` draft accepted, `0` decoys, `0` order flips) on `DOC-FRAME-72`.
- **`KG-4 PASS`:** Peak VRAM was **exactly `3,178,189,824 B` (`3,030.9 MiB`) across ALL 5 lengths (`16K, 64K, 131K, 262K, 524K`) — `0 B` growth**, mean `512K` latency **`116.93 ms`** (`< 150 ms`), scrambled null **`1/648` (`0.15%`)**, real NVML telemetry logged.
- **`KG-3 FAIL` (SOP-25 Expectation-Mismatch Inversion):**
  1. `edit_stress`: `S1-ISO-SYMCANCEL` got **`1/216` (`0.46%`)**, `S1-UNBALANCED` got **`0/216` (`0.00%`)** (vs gold ceiling `213/216` in Phase 1!).
  2. `T1-T3`: `S1-ISO-SYMCANCEL` got `193/648` (`29.78%`), `S1-UNBALANCED` got `199/648` (`30.71%`) (vs gold ceiling `639/648` in Phase 1!).
  3. `OOD-58`: `S1-UNBALANCED` (`309/360 = 85.83%`, `63/72` @ `512K`) **beat** `S1-ISO-SYMCANCEL` (`276/360 = 76.67%`, `56/72` @ `512K`) by **`+33` cases**, whereas `S1-ISO-SYMCANCEL` beat `S1-UNBALANCED` by `+7` (`45/72` vs `38/72`) on `DOC-FRAME-72`.
  4. `DOC-FRAME-72`: `S2-PAIRWISE-ANTISYM` dropped from `72/72` isolated to `50/72` end-to-end (`-22` cases) with `0` decoys.

## Part 1 — Exact SOP-25 Forensic Diagnosis (CPU-Only, Read-Only over `phase2/`)
Write a small Python analysis script (in `/tmp` or a clean analysis script — do NOT modify `phase2/` or invalidate `SHA256SUMS.txt`!) to inspect `phase2/QUERIES.csv`, `phase2/OUTPUTS.json.gz`, `phase2/SUMMARY.json`, `phase2/NVML.json.gz`, and `src/run_gpu_bench72.py` + `src/symcancel72.py` and answer with **exact counts and 1-equation/exact-mechanism proof**:
1. **Why did `edit_stress` get `0–1/216` and `T1-T3` get `193–199/648`?** Partition every failed case by failure stage (e.g., candidate extraction / zero candidates / wrong polarity / wrong graph adjudication / truncation / scoring prompt mismatch). Is it a retriever/extractor bug, a prompt-format mismatch, or a real model-level limitation?
2. **Why did `S2-PAIRWISE-ANTISYM` drop from `72/72` isolated to `50/72` end-to-end on `DOC-FRAME-72`?** Account for all 22 missed cases exactly.
3. **Why did `S1-ISO-SYMCANCEL` gain `+7` on `DOC-FRAME-72` while losing `-33` on `OOD-58` relative to `S1-UNBALANCED`?** Give the exact mathematical / score-margin decomposition across the 47 losses vs 14 gains.
4. **NVML Board-Power Summary:** Compute exact mean `nvml_avg_power_w`, total `joules`, `energy_wh_run`, `energy_j_per_tok`, and `energy_tok_per_j` across the 512K and full runs from `phase2/NVML.json.gz`.
5. **Exact Next-Unlock Prescription:** Based on the forensic counts, state the single sharpest falsifiable fix (e.g. exact operator / architecture change) to cure `KG-3` without breaking `KG-2` (`72/72` isolated, `0` order flips) or `KG-4` (`3,030.9 MiB` flat @ `512K`).

Save the complete internal diagnosis to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra72_symcancel_adjudicator/ASTRA72_GPU_DIAGNOSIS_REPORT.md`

## Part 2 — Ship Honest Study PR to `Moissanite-Labs/kernels` + Update `#103`
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!** Apply `apros` to ALL public writing (`README.md`, PR title/body, `#103` comment):
   - ZERO em/en dashes (`—`, `–`), ZERO `@`-mentions, ZERO internal IDs (`ASTRA-72`, `LPI-*`, `EXP-*`, `Track S*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`), ZERO model/vendor/CLI names (`gpt-6.3-astra`, `codex`, `claude`, `opus`, `gemini`, `vibe`, `mistral`), ZERO `/home/<user>` paths.
   - End PR body and `#103` comment with: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY public markdown/text AND on the live fetched PR body and `#103` comment -> **0 errors, 0 warnings!**
2. **Stage ONLY in `$HOME/.cache/pr_stage/kernels_symcancel_prov_graph/`** (delete after fresh-clone check!).
3. **Target directory in `Moissanite-Labs/kernels`:** `studies/symcancel-prov-graph/` on branch `feat/symcancel-prov-graph`.
   - Include clean `README.md` reporting the honest `PARTIAL_FAIL` (symmetry-cancellation & flat-512K memory wins + the exact forensic diagnosis of the edit-stress / short-task collapse and OOD centering trade-off, plus exact NVML board-power metrics with board-only disclaimer).
   - Include clean public-named source files (renaming `symcancel72.py`, `guard72.sh`, etc. to clean names with ZERO `72`/`ASTRA` internal IDs in filenames or contents, preserving standalone CPU `verify` + `mutate` + `3x R4` reproducibility!) and compact receipts (`PREREGISTRATION.json`, `SUMMARY.json`, `VERDICT.json`, `GPU_TEARDOWN.json`, `TEST_OPEN.json`, `R4_PARITY.json`, `VERIFICATION.json`, `MUTATIONS.json`, `QUERIES.csv`, compact NVML summary JSON).
   - **ZERO weights, ZERO files > 5 MiB, ZERO `.log`, ZERO `__pycache__`, ZERO `/home/` leaks!** (Do NOT commit large `.json.gz` if > 2 MiB; summarize `NVML.json.gz` cleanly if large.)
   - Generate `SHA256SUMS.txt` and verify `sha256sum -c SHA256SUMS.txt` RC=0 + standalone CPU `verify` RC=0!
   - Run `rg -in "[REDACTED_SECRET:unix_home_path]|ASTRA-?72|LPI-|EXP-|SOP-|CS-|AUDIT-|KG-[1-4]|gpt-6|codex|claude|opus|gemini|mistral|vibe|—|–" studies/symcancel-prov-graph/` -> ZERO hits!
4. **Push, Open PR, Comment on `#103`, Verify Live, and Clean Up:**
   - Push branch `feat/symcancel-prov-graph`, open PR via `gh pr create`, post concise honest update on `Moissanite-Labs/kernels#103`, verify both live bodies via `verify_apros_gate.py --dupes --strict` (`0/0`), fresh-clone verify `sha256sum -c SHA256SUMS.txt` RC=0, and delete all temp/staging dirs in `$HOME/.cache/pr_stage/`.
5. **Write Receipt:**
   Save `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra72_symcancel_adjudicator/SHIP_PR_RECEIPT.md` with: exact forensic summary (all 5 diagnostic questions in `<= 25L`), PR URL, commit SHA, `#103` comment URL, `apros` staged+live `0/0`, leak-scan `0`, fresh-clone RC=0, and cleanup confirmation.
