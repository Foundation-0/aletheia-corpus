# Task: Clean-Slate Fast M2-v2 Trainer (`train_vacuity_v2.py`) — <= 10 Turns, Zero Patching Old Trainer!

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=8`, `MKL_NUM_THREADS=8`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights/preds in `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`). Zero raw `/home/` paths. Do NOT edit shared ledgers yet.

## ANTI-ORBIT DIRECTIVE (CRITICAL — <= 10 TURNS TOTAL!)
- **DO NOT inspect or incrementally edit the old `train_vacuity_radar.py`!** That caused a 12-min edit loop!
- Read ONLY: (1) `dataset_manifest.json` + first 2 lines of `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/data/vacuity_corpus_v2.jsonl`, and (2) `vacuity_infer.py` (to match/keep CLI contract clean).
- Write **ONE** fresh, clean, fast, vectorized `track-s254-aletheia-micromodels/m2_vacuity_radar/train_vacuity_v2.py` (`<= 320 lines`, zero bare `assert`s) using `write_file` (`Overwrite=True`), run it ONCE synchronously, verify `3x -I` + `audit-check`, and emit `STAGE_M2_REPORT.md` + receipt!

## Fast Vectorized Architecture (< 90s Total CPU Training for All 4 Models + 3 Seeds!)
1. Load `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/data/vacuity_corpus_v2.jsonl` (`1,915` examples, `143` track groups, clean real catches stratified `192 / 64 / 64` across `train / val / test`). Verify strict `track_group` disjointness across splits (`fail-closed`).
2. Pre-extract & pre-tensorize ALL `1,915` examples ONCE before training into compact dense tensors:
   - Per-line hashed/vocab token bag + compact structural AST/syntax-role line vector `(N, max_lines=48, feat_dim)` (fast one-pass Python extraction `< 3s`!)
   - Snippet-level char 3–5 + code-token hashed TF-IDF / feature vector for `B1_tfidf_linear` and `B2_struct_mlp`.
3. Evaluate **4 models** on strictly held-out `test` using **explicit ID-aligned dicts `(example_id -> y_true, y_pred, p_vacuous, line_scores)`** (NEVER positional slices!):
   - `B0_regex`: deterministic keyword/regex null baseline
   - `B1_tfidf_linear`: L2 linear classifier over train-fit TF-IDF features
   - `B2_struct_mlp`: compact structural MLP (`~150K` params, `epochs=15`, `batch_size=64`)
   - **`M2_vacuity_radar`**: fast vectorized **2-layer Dilated-1D-Conv + Line-Attention Hybrid Line+Snippet Tagger** (`~0.5M–1.5M` params, `<= 3 MiB` INT8, `batch_size=64`, `epochs=15`, `torch.set_num_threads(8)`, 3 seeds `[42, 137, 2026]`, gentle `w=2.0` weight on `real_audit_catch` tuned on `val` only!) jointly predicting 13-class snippet logits (`CLEAN` + `V01..V12`), per-line suspect probabilities `p_line(i)`, and calibrated `CLEAN / SUSPECT / UNCERTAIN` abstention band!
   - Include `R5` shuffled-label null probe (same promoted architecture on shuffled train labels → verify held-out macro-F1 collapses `< 0.15`!).
4. Export promoted best-`val` model to `$HOME/hf-releases/aletheia-micromodels/m2-vacuity-radar/`:
   - Symmetric INT8 checkpoint (`<= 4 MiB`), `config.json`, `test_predictions_aligned.jsonl` (with `_meta` + every held-out `test` example's `id`, `origin`, `y_true`, `y_pred`, `p_vacuous`, `top3_lines`), and `SHA256SUMS`!
   - Keep/sync `vacuity_infer.py` (`--file` / `--diff` / `--stdin`, SHA-256 + `O_NOFOLLOW` load, `<= 15 ms` CPU p99, `>= 98%` INT8↔FP32 agreement, `0` GPU!).
5. Update `test_vacuity_radar.py` (`0` bare `assert`s) to independently re-derive ALL `STAGE_M2_VERDICT.json` metrics (`overall`, `obfuscated`, **aligned held-out `real_audit_catch` (`n=64`)**, `real_clean` FPR, line Top-3 hit) from `test_predictions_aligned.jsonl` (`<= 1e-4` tolerance!) + live INT8 CLI smoke + corrupted-SHA fail-closed + `SHA256SUMS` check!
6. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_build_vacuity_corpus.py` & `test_vacuity_radar.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m2_vacuity_radar --safety-scan` + `sha256sum -c SHA256SUMS` — ALL PASS!
7. Update `STAGE_M2_REPORT.md` & write `scratch/M2_V2_VACUITY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table (`overall` macro-F1/AUROC, `obfuscated` recall/F1, **aligned held-out `real_audit_catch` (`n=64`) recall/F1**, `real_clean` FPR, line Top-3 hit), params, INT8 MiB, p50/p99 ms, INT8 agreement, train wall seconds, honest `KG-1..KG-3`, `3x -I` + `audit-check` PASS, and SHA-256s.
