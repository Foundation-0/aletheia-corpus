# Task: Dec-26 Ledger Sealing, Errata Reconciliation & Dory-v2 Checksums (H4=0, ZERO GPU, ZERO Lake)

You are executing a mechanical, exact-truth documentation and checksum sealing pass in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
STRICT RULES:
- ZERO GPU runs, ZERO `lake build`, ZERO Claude calls (`H4=0`), ZERO fabricated numbers (read every number verbatim from the primary T0 files below).
- Do NOT push `aletheia-corpus` or run `kaizen_mechanical_sync.py --push` (another step runs that right after you finish).
- Keep all edits surgical, append-only on `AUDIT_LOG.md`, and verify every modified file.

## Primary T0 Sources to Read Verbatim
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage1_genesis/STAGE1_GPU_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0_sm86_calibration/STEP0_FINDINGS.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0b_static_cp_async/STEP0B_FINDINGS.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/WINNER_BUILD_FINDINGS.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/DIAL_SUITE_PR_RECEIPT.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/BLOG_V3_FINDINGS.md`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/OPUS56_WHYPEEL_BEDROCK.md`
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/ROUND2_UNIFIED_SYNTHESIS.md`
9. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/OTHER_ARTIFACTS_WHYPEEL.md`

## Required Actions
1. **Seal `verification/AUDIT_LOG.md`** (inspect tail first to match exact formatting/numbering):
   - Append verified, Law-4-tagged entries covering:
     (a) `FC-Net v1` Stage-1 RTX 3080 GPU Falsification (`LPI-370` -> `FAIL` on seeds `370/371`, `KG-V1-1..5 FAIL`, `KG-V1-6 PASS 12/12`, plus `SOP-25` unexpected `fc_static` `4×` OOD `LM@1024=1.404` & `775.3 B/s` 4K decode win, pivoting to `FC-Net v2` Stage-2);
     (b) Real-Silicon RTX 3080 (`sm_86`) `Step 0` calibration (`STEP0_PCIE=PASS` `186` probes, `1.757×` dual, `0/372` rev, `B=3` vs `B=5 = 1.000668×`; `STEP0_CP_ASYNC=FAIL` `8.27%/6.48%`, `3.602×` immediate vs `2.165×` `switch(k)`, XOR `3.689×` SMEM collapse);
     (c) Real-Silicon RTX 3080 (`sm_86`) `Step 0B` static-immediate `cp.async.wait_group <K>` (`STEP0B_CP_ASYNC_STATIC=FAIL` strictly at `6.90%` vs `5.0%` gate, `1/404` rev at `3.138%`, depth-6 `B_sat=6` plateau, while static linearizer beat BOTH baselines in `294/294` cells at `3.123×` median vs naive / `1.452×` vs batched fence);
     (d) `Dory-2.0-4B-CrystalSpec-v2` surgical 2-arm RTX 3080 build (`STILL_MIXED` vs Stage-1B STEM NLL; `V2_PARETO_W8_GAUGE` `3.042 GiB`, beats BF16 on all 4 PPLs, record `k4_geomean 7.5510`, `KL 0.0558`, `Top-1 88.50%`, `5.66 tok/s`; `V2_EQ_RMS_GAUGE` `2.840 GiB`, `6.99 tok/s`, awaiting PI HF publish selection);
     (e) `Foundation-0/math0#350` (`caa37bd2...`, Bronze Dial compiler/Lean/C++20/SV suite) & `Foundation-0/math0#351` (`04755023...`, Blog Post 05 v3 with `35` inline interactive figures, `19,757` checks, `10/10` mutations).
2. **Update `cartography/PI_IDEAS_LEDGER.md` & check `cartography/EXPERIMENTATION_QUEUE.md`:**
   - Update `LPI-370` (`FC-Net v1` GPU `FAIL` + `fc_static` win -> `FC-Net v2` active) and `LPI-372` (mark shipped PRs `#350/#351` + `Step 0/0B` real-silicon verdicts + `B_sat=6` / `fc_static` saturation-cliff convergence).
   - Verify `EXPERIMENTATION_QUEUE.md` remains `<=25` open WIP rows (archive/close any already-completed rows for `LPI-372` / `Step 0` / `Step 0B` / `FC-Net v1` if still open!).
3. **Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/SHA256SUMS`:**
   - Hash all non-weight verification/report/script/JSON files in `dory2_crystalspec_v2/` (exclude any large `*.safetensors` / `*.bin` weights if present; verify `WEIGHTS=0` in `expedition/`!) and verify `sha256sum -c SHA256SUMS` passes `100%`.
4. **Fix Stale Doc Claims & Errata:**
   - Update `BLOG_V3_FINDINGS.md` line 2 (`Not pushed` -> pushed live at commit `04755023326d7513f7ac47778f9754264783d2ec`, PR `Foundation-0/math0#351`).
   - Patch the exact errata in `ROUND2_UNIFIED_SYNTHESIS.md` (lines ~22/40/68/72/74 flagged in `OPUS56_WHYPEEL_BEDROCK.md`, preserving an honest correction note).
   - Inspect the 3 diffs noted at `BLOG_V3_FINDINGS.md:27` (`OTHER_ARTIFACTS_WHYPEEL.md` §6 Holm values, `72/72` grid 6 vs 7 exceptions, `542` vs `338` generators) against primary oracle JSONs/scripts in `other_artifacts_deep/` and `dial_compiler_suite/`, and record the exact ground-truth verdict in your receipt (do NOT edit `math0#351` yet — just tell us definitively which side is right!).
5. **Verify:**
   - Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md --safety-scan --safety-max-file-bytes 33554432` (do NOT pass `--include-host-hygiene` on `AUDIT_LOG.md` per SOP-11) and verify exit 0.
   - Verify `sha256sum -c [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/SHA256SUMS` exit 0.
6. **Output Receipt:**
   - Write a compact (`<=30` lines) receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LEDGER_SEAL_DEC26_RECEIPT.md` summarizing every edit, exact SHA-256s, `audit-check` RC, WIP count, and the ground-truth verdict on the 3 `#351` blog diffs.
