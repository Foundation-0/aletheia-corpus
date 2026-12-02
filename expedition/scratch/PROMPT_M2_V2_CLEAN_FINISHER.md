# Task: M2-v2 Focused Finisher — Clean `real_audit_catch` Labels, Fix Alignment, Train & Verify `aletheia-vacuity-radar`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`), `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `WEIGHTS=0` in `expedition/`, zero raw `/home/` paths, do NOT edit shared ledgers.

## Turn-Budget Discipline (CRITICAL — finish in <=16 turns, <300s!)
Do NOT spend 30 turns inspecting individual files! Check existing changes in 1–2 commands, edit `build_vacuity_corpus.py` + `train_vacuity_radar.py` + `test_vacuity_radar.py`, run ONCE, verify `3x -I` + `audit-check`, write `STAGE_M2_REPORT.md` + receipt!

## Exact Root Causes Found (Fix Both Cleanly!)
1. **Clean `real_audit_catch` Ground Truth:** In M2a, some mined `real_audit_catch` samples were error-message strings (e.g. `"axiom print count mismatch"` inside clean verifiers) rather than genuine escapes — AND nearly all landed in `val`. Filter `real_audit_catch` strictly to **genuine verified escapes/catches** (e.g., `track-s95` R10+ escape batteries, `publish/aletheia-s168-velocity-engine` negative audit/mutate fixtures, AST-confirmed real catches excluding string-literal error messages!), and stratify `real_audit_catch` track groups cleanly across **`train` (~60%), `val` (~20%), `test` (~20%)** while preserving **100% strict `track_group` disjointness** across `train/val/test`!
2. **Exact ID-Aligned Metrics & Re-Derivation:** In `train_vacuity_radar.py`, compute EVERY slice metric (`overall`, `direct`, `obfuscated`, `real_audit_catch` on held-out `test`, `real_clean` FPR, line Top-3 hit) strictly from **explicit `(example_id -> y_true, y_pred, p_vacuous)` aligned dicts**, save `test_predictions_aligned.jsonl` to `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`, and enforce exact re-derivation (`<= 1e-4`) inside `test_vacuity_radar.py`!

## Execution Steps
1. Inspect `git status` / `ls -la track-s254-aletheia-micromodels/m2_vacuity_radar/` in ONE command to reuse any edits already made.
2. Update `build_vacuity_corpus.py` (v2) → run to export `vacuity_corpus_v2.jsonl` + updated `dataset_manifest.json` (confirm `real_audit_catch` present in `train`, `val`, AND `test`, strictly track-disjoint!).
3. Update `train_vacuity_radar.py` → run CPU-only (`torch.set_num_threads(4)`, 3 seeds `[42, 137, 2026]`, comparing `B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`) → export `<= 4 MiB` INT8 + `SHA256SUMS` + `test_predictions_aligned.jsonl` + updated `STAGE_M2_VERDICT.json`.
4. Update & run `test_vacuity_radar.py` + `test_build_vacuity_corpus.py` **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` — ALL PASS!
5. Update `STAGE_M2_REPORT.md` & write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table (`overall` F1/AUROC, `obfuscated` recall/F1, **aligned `real_audit_catch` test recall/F1**, `real_clean` FPR, line Top-3), params, INT8 MiB, p50/p99 ms, `KG-1..KG-3`, `3x -I` + `audit-check` + alignment re-derivation PASS, and SHA-256s.
