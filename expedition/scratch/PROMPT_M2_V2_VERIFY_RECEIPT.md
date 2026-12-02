# Task: M2-v2 Verify & Receipt — `aletheia-vacuity-radar` (<= 8 turns, ZERO retraining!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero raw `/home/` paths, `WEIGHTS=0` & `ELF=0` in `expedition/`, do NOT retrain models or edit shared ledgers yet.

## Context
`train_vacuity_v2.py` ALREADY finished and wrote the brand-new `STAGE_M2_VERDICT.json` (`18d05d962d88`, `4,135 B`) + checkpoints in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`!

## Steps (<= 8 turns!)
1. Read `track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json` and check `ls -la $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`.
2. Ensure `test_vacuity_radar.py` (`0` bare `assert`s) checks exact ID-aligned re-derivation (`<= 1e-4`) from `test_predictions_aligned.jsonl` against `STAGE_M2_VERDICT.json` (including held-out `test` `real_audit_catch` `n=64` recall/F1 and `obfuscated` recall/F1!), live `vacuity_infer.py` INT8 CLI smoke, `R5` corrupted-SHA fail-closed, and `SHA256SUMS`!
3. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `test_build_vacuity_corpus.py` and `test_vacuity_radar.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` + `(cd $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar && sha256sum -c SHA256SUMS)` — ALL PASS!
4. Update `STAGE_M2_REPORT.md` to match the new `STAGE_M2_VERDICT.json` (`18d05d962d88`) honestly (Law 3/4) and write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat):
   - Full 4-model held-out `test` table (`B0_regex`, `B1_tfidf_linear`, `B2_struct_mlp`, `M2_vacuity_radar`): overall macro-F1/AUROC, `obfuscated` recall/F1, **aligned held-out `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, line Top-3 hit.
   - Promoted model params, INT8 MiB, CPU p50/p99 ms, INT8↔FP32 agreement, honest `KG-1..KG-3` verdicts.
   - `3x -I` + aligned re-derivation + `audit-check` + `SHA256SUMS` PASS + SHA-256s.
