# Task: M2-v2 Uncontended Training, Aligned Re-Derivation, & Receipt — `aletheia-vacuity-radar`

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `MKL_NUM_THREADS=4`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` in `expedition/` (all weights in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`). Zero raw `/home/` paths. Do NOT edit shared ledgers yet.

## Context (V2 Corpus Already Built!)
The prior step ALREADY built the upgraded v2 corpus (`1,915` examples, `143` track groups, clean real catches stratified `192 / 64 / 64` across `train / val / test`, `B0` obf recall `0.1154`) and exited early while training.

## Steps (<= 14 turns, run synchronously and wait for training to finish!)
1. In ONE shell command, check `pgrep -fa train_vacuity || true` and `ls -la track-s254-aletheia-micromodels/m2_vacuity_radar/ $HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`.
2. Do NOT run training in background and exit! Run `train_vacuity_radar.py` **synchronously** (`CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`) so it finishes cleanly, writes `test_predictions_aligned.jsonl` + `STAGE_M2_VERDICT.json` + INT8 weights + `SHA256SUMS` in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`.
3. Verify ALL slice metrics in `STAGE_M2_VERDICT.json` (`overall`, `obfuscated`, **`real_audit_catch` on held-out `test` (`n=64`)**, `real_clean` FPR, line Top-3 hit) match exact re-derivation from `test_predictions_aligned.jsonl` within `1e-4` inside `test_vacuity_radar.py`!
4. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `test_build_vacuity_corpus.py` and `test_vacuity_radar.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` + `sha256sum -c SHA256SUMS` — ALL PASS!
5. Update `STAGE_M2_REPORT.md` & write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table (`overall` F1/AUROC, `obfuscated` recall/F1, **aligned held-out `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, line Top-3 hit), params, INT8 MiB, p50/p99 ms, honest `KG-1..KG-3`, `3x -I` + alignment re-derivation + `audit-check` PASS, and SHA-256s.
