# Task: M3b Finisher — Complete `aletheia-operator-fingerprint` Run, `3x -I` + R5 + `audit-check`, & Receipt (<300s)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
CPU-only (`CUDA_VISIBLE_DEVICES=""`), `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `WEIGHTS=0` in `expedition/` (all weights in `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/`), zero raw `/home/` paths, do NOT modify `build_operator_corpus.py` or shared ledgers.

## Strict Focus (Reuse Existing Work — Finish in <15 turns!)
1. Run ONE command `ls -la track-s254-aletheia-micromodels/m3_operator_fingerprint/ $HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/` to see what already exists (`operator_infer.py` is already written!).
2. If `STAGE_M3_VERDICT.json` or INT8 checkpoint does not exist yet, run `train_operator_fingerprint.py` (CPU-only, fast vectorized training, 3 seeds `[42, 137, 2026]`, ensuring ALL metrics are computed from strictly aligned `(example_id -> y_true, score)` dicts with ZERO index misalignment!).
3. Ensure `test_operator_fingerprint.py` (`0` bare `assert`s) checks:
   - Exact re-derivation of `STAGE_M3_VERDICT.json` metrics from per-example test predictions (within `1e-4`),
   - FP32 vs INT8 cosine parity (`max_abs_err <= 0.03`),
   - `R5` shuffled-label null (hard-slice AUROC collapses near `0.50`),
   - `R5` 1-byte corrupted checkpoint SHA fail-closed,
   - Live `operator_infer.py` CLI smoke test on cross-domain bridge vs Law-5 smuggling pair,
   - `SHA256SUMS` valid in `$HOME/hf-releases/aletheia-micromodels/m3-operator-fingerprint/` & `WEIGHTS=0` in track dir.
4. Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_operator_fingerprint.py` AND run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m3_operator_fingerprint --safety-scan` — ALL PASS!
5. Write `STAGE_M3_REPORT.md` (clean Law-4/Law-5 technical report, zero raw `/home/` paths) and `scratch/M3B_OPERATOR_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with:
   - Exact 4-model held-out test table (`B0_bm25_tfidf`, `B1_linear_siamese`, `B2_domain_adversarial_mlp`, `M3_operator_fingerprint`): overall AUROC/PR-AUC, **hard Law-5 smuggling slice AUROC/F1** (vs BM25's `0.0517`), unseen anchor `Recall@1`/`Recall@5`/`MRR`, and lexical-overlap Pearson `r` on negatives.
   - Promoted model params, INT8 size (`MiB`), CPU p50/p99 latency (`ms`), INT8 cosine `max_abs_err`, honest `KG-1..KG-3` verdict, `3x -I` + `audit-check` results, and SHA-256s.
