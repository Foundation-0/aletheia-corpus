# Task: Clean-Slate Fast M4b Trainer, INT8 Exporter, & Verifier — `aletheia-steelman-lens` (<= 12 Turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=8`, `MKL_NUM_THREADS=8`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights/preds in `$HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/`). Zero raw `/home/` paths. Do NOT touch `build_steelman_corpus.py` or shared ledgers yet.

## ANTI-ORBIT DIRECTIVE (CRITICAL — <= 12 TURNS!)
- Read ONLY `track-s254-aletheia-micromodels/m4_steelman_lens/dataset_manifest.json` + first 2 lines of `$HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/data/steelman_corpus.jsonl` in Turn 1.
- Write ONE clean, pre-tensorized, vectorized `track-s254-aletheia-micromodels/m4_steelman_lens/train_steelman.py` (`<= 300 lines`, `0` bare `assert`s) using `write_file` (`Overwrite=True`), run ONCE synchronously (`<= 60s` total CPU training!), export INT8 + `test_predictions_aligned.jsonl` + `SHA256SUMS`, write `steelman_infer.py` & `test_steelman_lens.py`, verify **`3x -I`** + `audit-check`, and write `STAGE_M4_REPORT.md` + `<= 18L` receipt!

## Fast Vectorized Dual-Head Training & Honest 4-Model Ablation (`2,943` pairs, `1,422` disjoint groups)
Splits strictly group-disjoint (`train=1913 / val=441 / test=589`; `real_expedition=2,683`, `controlled_contrast=260`; `B0_keyword` real-only macro-F1: `L2=0.5838`, `L5=0.7472`).
Fit ALL vocabularies/TF-IDF/scalers strictly on **`train` ONLY**!
Pre-extract separate compact `(claim_vec, evidence_vec, interaction_feats=[|c-e|, c*e, jaccard, numeric_density, caveat_cue_diff])` tensors ONCE (`< 3s`), then train vectorized (`batch_size=64`, `epochs=18`, `torch.set_num_threads(8)`, 3 seeds `[42, 137, 2026]` — `< 45s` total CPU!):
1. **`B0_keyword`**: deterministic keyword baseline (`L2 ~0.58`, `L5 ~0.75`).
2. **`B1_tfidf_linear`**: L2 linear multi-class baselines on concatenated claim+evidence TF-IDF features.
3. **`B2_concat_mlp`**: standard single-stream concat MLP (`~200K` params, NO claim-vs-evidence cross-interaction or dual-head sharing).
4. **`M4_steelman_lens`**: Compact **Dual-Stream Claim-Evidence Interaction Encoder (`~0.5M–2.0M` params, `<= 4 MiB` INT8, `< 5 ms` CPU!)** with shared representation + explicit cross-interaction `[h_c, h_e, |h_c - h_e|, h_c * h_e]` feeding TWO heads + explicit calibrated `CONFIDENT / UNCERTAIN` abstention flag:
   - **Head 1 (`L2` Law-2 Fault Diagnosis):** `L2_VERIFIED_SOUND`, `L2_PROTOTYPE_FRICTION`, `L2_REAL_OBSTRUCTION`
   - **Head 2 (`L5` Law-5 Scope Integrity):** `L5_SCOPE_HONEST`, `L5_SCOPE_INFLATION`, `L5_VOCAB_SMUGGLING`
- Compute EVERY held-out `test` metric strictly from **explicit ID-aligned dicts `(example_id -> origin, l2_true, l2_pred, l5_true, l5_pred, probs)`** and save `test_predictions_aligned.jsonl`! Report BOTH **`real_expedition`-only** AND **`overall`** slices transparently (explicitly noting the real-only `L5_SMUGGLING` support=1 caveat!).
- Run `R5` shuffled-label null using the **exact same promoted architecture** fit strictly on `train` (verify test macro-F1 collapses near chance!).

## Strict Law-3 Kill Gates (`KG-1..KG-3`), INT8 Export, & Verification
- `KG-1`: On held-out `test`, promoted model beats `B0_keyword` on BOTH `L2` real-only macro-F1 (target `>= +0.10` over `0.5838`!) AND `L5` overall macro-F1 (target `>= +0.08` over `0.7926` or strong margin over `B0`/`B1` — report honestly!).
- `KG-2`: Quantized INT8 checkpoint `<= 22 MiB` (target `<= 4 MiB`, `$HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/` + `SHA256SUMS`), `WEIGHTS=0` in `expedition/`, CPU p99 `<= 15 ms` (target `< 5 ms`), `0` GPU, INT8↔FP32 agreement `>= 98%` / `max_abs_err <= 0.03`.
- `KG-3`: `test_steelman_lens.py` (`0` bare `assert`s) re-derives ALL `STAGE_M4_VERDICT.json` metrics from `test_predictions_aligned.jsonl` (`<= 1e-4`), checks `R5` shuffled-label null, `R5` corrupted-SHA fail-closed, live `steelman_infer.py` CLI (`--claim` `--evidence`), and `SHA256SUMS`!
- Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_build_steelman_corpus.py` & `test_steelman_lens.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m4_steelman_lens --safety-scan` — ALL PASS!
- Write `STAGE_M4_VERDICT.json`, `STAGE_M4_REPORT.md`, & `scratch/M4B_STEELMAN_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table (`real_expedition` + `overall` L2 & L5 macro-F1/AUROC), params, INT8 MiB, p50/p99 ms, INT8 agreement, honest `KG-1..KG-3`, `3x -I` + `audit-check` PASS, and SHA-256s.
