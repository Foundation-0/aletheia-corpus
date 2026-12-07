# Task: Clean-Slate Fast M3b Trainer & Verifier — `aletheia-operator-fingerprint` (<= 12 Turns!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=8`, `MKL_NUM_THREADS=8`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights/preds in `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/`). Zero raw `/home/` paths. Do NOT touch `build_operator_corpus.py` or shared ledgers yet.

## ANTI-ORBIT DIRECTIVE (CRITICAL — <= 12 TURNS!)
- Read ONLY `dataset_manifest.json` + first 2 lines of `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/data/operator_pairs.jsonl` + `operator_infer.py` (in ONE parallel turn!). Do NOT patch slow legacy training scripts!
- Write ONE clean, pre-tensorized, vectorized `track-s254-aletheia-micromodels/m3_operator_fingerprint/train_operator_v2.py` (`<= 300 lines`, `0` bare `assert`s) using `write_file` (`Overwrite=True`), run ONCE synchronously (`<= 60s` total CPU training!), verify `3x -I` + `audit-check`, and write `STAGE_M3_REPORT.md` + receipt!

## Fast Vectorized Training & Honest 4-Model Ablation (`779` anchors, `2,379` pairs)
Dataset splits strictly portal/track-disjoint (`train=1593 / val=322 / test=464`; BM25 null collapses to **`0.2490` overall / `0.0517` hard Law-5 smuggling slice**!).
Fit ALL vocabularies/TF-IDF/scalers strictly on **`train` ONLY**!
Pre-extract compact char 3–5 + domain-stripped token bag vectors for ALL `779` unique anchors ONCE (`< 2s`), then train vectorized (`batch_size=64`, `epochs=20`, `torch.set_num_threads(8)`, 3 seeds `[42, 137, 2026]` — `< 45s` total CPU!):
1. **`B0_bm25_tfidf`**: lexical null baseline (`~0.24` overall / `~0.05` hard-slice AUROC).
2. **`B1_linear_siamese`**: train-fit TF-IDF → learned linear projection to `S^{63}` with hard-negative cosine margin loss.
3. **`B2_domain_adv_mlp`**: 2-layer MLP encoder to `S^{63}` + Gradient-Reversal domain-invariance head + hard-negative margin loss.
4. **`M3_operator_fingerprint`**: Compact **Residual MLP / Bottleneck Operator-Structure Encoder (`d=64` unit sphere, `~0.5M–2.5M` params, `<= 4 MiB` INT8, `< 5 ms` CPU!)** jointly trained with:
   - Hard-negative cosine margin + InfoNCE loss pushing `hard_smuggling_neg` apart (`m >= 0.45`),
   - 16-class operator auxiliary CE (`OP01..OP16`) on train anchors ONLY,
   - Lexical-overlap decorrelation penalty discouraging high cosine on high-Jaccard negatives!
- Compute EVERY held-out `test` metric strictly from **explicit ID-aligned dicts `(pair_id -> y_true, pair_type, cos_sim)`** (and save `test_predictions_aligned.jsonl`!):
  - Overall AUROC & PR-AUC (`bridge` vs all negs)
  - **Hard Law-5 Anti-Smuggling Slice AUROC & F1** (`cross_domain_bridge` vs `hard_smuggling_neg`, vs BM25 `0.0517`!)
  - Unseen anchor (`155` test anchors) Operator Retrieval `Recall@1`, `Recall@5`, `MRR`
  - Lexical smuggling Pearson `r(cos_sim, jaccard)` on negatives
  - `R5` shuffled-label null using the SAME promoted architecture fit strictly on train (verify hard-slice AUROC collapses near `0.50`!).

## Export (`<= 10 MiB` INT8), CLI, & Strict Verification (`3x -I` + `audit-check`)
- Export promoted best-`val` model to `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/` (`model_int8.json` or `.bin` `<= 10 MiB`, `config.json`, `test_predictions_aligned.jsonl`, `SHA256SUMS`), keeping `operator_infer.py` synced (`O_NOFOLLOW` + SHA-256 verification, CPU p99 `<= 15 ms`, INT8↔FP32 cosine `max_abs_err <= 0.03`, `0` GPU!).
- Write `test_operator_fingerprint.py` (`0` bare `assert`s) re-deriving ALL `STAGE_M3_VERDICT.json` metrics from `test_predictions_aligned.jsonl` (`<= 1e-4`), verifying FP32↔INT8 parity, `R5` shuffled-label null, `R5` 1-byte corrupted checkpoint fail-closed, live `operator_infer.py` CLI smoke, and `SHA256SUMS`!
- Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_operator_fingerprint.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m3_operator_fingerprint --safety-scan` — ALL PASS!
- Write `STAGE_M3_REPORT.md` & `scratch/M3B_OPERATOR_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table, params, INT8 MiB, p50/p99 ms, INT8 parity, honest `KG-1..KG-3`, `3x -I` + `audit-check` PASS, and SHA-256s.
