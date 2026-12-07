# Task: Stage M2-v2 — Fix Real-Audit-Catch Alignment Bug & Real-World Generalization in `aletheia-vacuity-radar`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` in `expedition/` (all weights in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`). Zero raw `/home/` paths. Do NOT modify shared ledgers yet.

## Exact Law-3 Defect Found in M2-v1 (Fix Both Root Causes!)
1. **Prediction-Index Alignment Bug:** `train_vacuity_radar.py` scored `real_audit_catch` against misaligned `val` indices (`0.6855`), whereas true aligned recall on `real_audit_catch` (`n=53`) was only `7/53` (`0.1321`, below `B0_regex` `0.3585`).
2. **Real-Catch Train/Val/Test Distribution Gap:** Almost all (`53/56`) `real_audit_catch` examples landed in `val` (leaving ~0 in `train` and ~0 in `test`!), so M2-v1 learned ONLY synthetic AST mutants (`1.000` obfuscated recall!) and never learned real in-the-wild audit catch patterns!

## Steps
1. **Upgrade `build_vacuity_corpus.py` (v2 — Stratified Track-Grouped Real Catches):**
   - Inspect `real_audit_catch` sources in `build_vacuity_corpus.py` and expand real historical catch coverage cleanly across existing on-disk fixtures (`track-s95` R10+ escape batteries, `publish/aletheia-s168-velocity-engine/tests/` negative audit/mutate fixtures, `verification/checks/` caught scripts, and real multi-function clean files!).
   - Stratify **`real_audit_catch` track groups** across **`train` (~60%), `val` (~20%), and `test` (~20%)** while preserving **100% strict `track_group` disjointness** across `train / val / test` (ZERO file or track overlap — verified by `R5` test!).
   - Export `vacuity_corpus_v2.jsonl` to `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/data/` and update `dataset_manifest.json` with exact `real_audit_catch` counts in `train`, `val`, and `test`.
2. **Fix Alignment Bug & Train M2-v2 (`train_vacuity_radar.py`):**
   - Compute EVERY slice metric (`overall`, `ast_mutant_direct`, `ast_mutant_obfuscated`, **`real_audit_catch` in held-out `test`**, and `real_clean` FPR!) directly from **explicit `(example_id -> y_true, y_pred, p_vacuous)` aligned dicts** (NEVER positional slices that can desync!).
   - Save per-example held-out `test` aligned predictions (`test_predictions_aligned.jsonl` in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`) so `test_vacuity_radar.py` independently re-derives EVERY metric in `STAGE_M2_VERDICT.json` to `1e-6`!
   - Upweight `real_audit_catch` examples gently in training (`w=2.0` or class-balanced sampling — tuned strictly on `val`!) and train 3 seeds (`[42, 137, 2026]`) comparing `B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, and `M2_vacuity_radar` (`~1.2M–2M` params, `<= 4 MiB` INT8, `<5 ms` CPU!).
   - Export promoted INT8 checkpoint + `SHA256SUMS` to `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`.
3. **Verify `3x -I` + Strict Alignment Re-Derivation + `audit-check`:**
   - Update `test_vacuity_radar.py` to independently re-derive ALL `STAGE_M2_VERDICT.json` metrics (including held-out `test` `real_audit_catch` recall/F1 and `obfuscated` recall/F1) from `test_predictions_aligned.jsonl` + live `vacuity_infer.py` INT8 execution — failing if ANY metric differs by `>1e-4`!
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `test_build_vacuity_corpus.py` AND `test_vacuity_radar.py` + `aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` — ALL PASS!
4. **Update `STAGE_M2_VERDICT.json`, `STAGE_M2_REPORT.md`, & Write `<= 18 line` Receipt `scratch/M2_V2_VACUITY_RECEIPT.md`:**
   - Full 4-model held-out `test` table (`overall` macro-F1/AUROC, `obfuscated` recall/F1, **aligned held-out `real_audit_catch` recall/F1**, `real_clean` FPR, line Top-3 hit).
   - Params, INT8 size (`MiB`), CPU p50/p99 latency (`ms`), INT8 agreement, `KG-1..KG-3` honest verdict, `3x -I` + `audit-check` + alignment re-derivation check, and SHA-256s.
