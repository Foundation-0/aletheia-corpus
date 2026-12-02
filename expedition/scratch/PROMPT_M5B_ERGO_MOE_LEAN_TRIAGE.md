# Task: Stage M5b — Clean-Slate Fast Trainer & Verifier for `aletheia-lean-triage` (w/ Ergo-Inspired `ReLU²` Micro Sigmoid-MoE Arm!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=8`, `MKL_NUM_THREADS=8`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights/preds in `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/`). Zero raw `/home/` paths. Do NOT edit `build_lean_corpus.py` or shared ledgers yet.

## ANTI-ORBIT DIRECTIVE (<= 12 TURNS!)
1. Read `track-s254-aletheia-micromodels/m5_lean_triage/dataset_manifest.json` + first 2 lines of `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/data/lean_triage_corpus.jsonl` in Turn 1 (dataset is ALREADY built!).
2. Verify `test_build_lean_corpus.py` passes `3x -I` (if missing, write concise `test_build_lean_corpus.py` checking strict track/file disjointness & `R5` proof-body anti-leakage).
3. Write ONE clean, pre-tensorized, vectorized `track-s254-aletheia-micromodels/m5_lean_triage/train_lean_triage.py` (`<= 320 lines`, `0` bare `assert`s) and run ONCE synchronously (`<= 60s` total CPU training!) comparing **4 models** on strictly track-disjoint held-out `test`:
   - **`B0_length_heur`**: goal-length / symbol-count rule baseline
   - **`B1_tfidf_linear`**: train-fit char+Lean-token TF-IDF linear classifier (`proof_tier` 3-class + `tactic_family` 6-class)
   - **`B2_dense_mlp`**: parameter-matched standard dense GELU MLP (`~200K–500K` params, `batch_size=64`, `epochs=18`, 3 seeds `[42, 137, 2026]`)
   - **`M5_ergo_micro_moe`**: **Ergo-Inspired Micro Sigmoid-MoE** (`~250K–600K` params, `<= 2 MiB` INT8, `< 3 ms` CPU):
     - Non-gated **`ReLU²`** (`F.relu(x).square()`) experts (`8` routed micro-experts, `top-2` **sigmoid** routing + `sqrt(2)` scale + aux-free **`router_bias`** load balancing!)
     - 1 shared dense `ReLU²` expert + **per-expert output RMSNorm** before residual sum!
     - Multi-task heads: `proof_tier` (`TIER_TRIVIAL_1LINE`, `TIER_MEDIUM_MULTI`, `TIER_HARD_STRUCTURAL` — routing easy/medium goals straight to local `aletheia-prover-0.5b`!), `tactic_family` (`6` classes), `proof_lines_log1p` (MAE/R²), and calibrated `ROUTE_PROVER_05B | ESCALATE_FRONTIER | UNCERTAIN`!
   - Fit ALL vocabularies/scalers strictly on **`train` ONLY**! Compute EVERY metric from explicit ID-aligned dicts (`test_predictions_aligned.jsonl`)! Include same-architecture `R5` shuffled-label null fit strictly on `train`!
   - **Law-3 Honesty:** Promote whichever architecture genuinely wins on `val` macro-F1 without cherry-picking; report all 4 transparently!

## Export (`<= 4 MiB` INT8), CLI (`lean_triage_infer.py`), & Strict Verification (`3x -I` + `audit-check`)
- Export promoted model to `$HOME/hf-releases/aletheia-micromodels/m5-lean-triage/` (`model_int8.json` `<= 4 MiB`, `config.json`, `test_predictions_aligned.jsonl`, `SHA256SUMS`).
- Write `track-s254-aletheia-micromodels/m5_lean_triage/lean_triage_infer.py` (`--lean-file <path>` or `--goal <str>`, parses every `theorem`/`lemma` goal signature cleanly, SHA-256 + `O_NOFOLLOW` load, emits strict JSON ranking goals into `ROUTE_PROVER_05B` vs `ESCALATE_FRONTIER` with `tactic_family`, `latency_ms`, `model_sha256`; `<= 10 ms` p99 CPU, `0` GPU!).
- Write `track-s254-aletheia-micromodels/m5_lean_triage/test_lean_triage.py` (`0` bare `assert`s) re-deriving ALL `STAGE_M5_VERDICT.json` metrics from `test_predictions_aligned.jsonl` (`<= 1e-4`), verifying INT8↔FP32 parity (`>= 98%` agreement), `R5` shuffled-label null, `R5` corrupted-SHA fail-closed, live `lean_triage_infer.py` CLI smoke on a real `.lean` file, and `SHA256SUMS`!
- Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_build_lean_corpus.py` & `test_lean_triage.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m5_lean_triage --safety-scan` — ALL PASS!
- Write `STAGE_M5_VERDICT.json`, `STAGE_M5_REPORT.md`, & `scratch/M5B_LEAN_TRIAGE_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) with full 4-model held-out `test` table (`proof_tier` macro-F1/AUROC, `tactic_family` macro-F1, `proof_lines` MAE), params, INT8 MiB, p50/p99 ms, INT8 agreement, honest `KG-1..KG-3`, `3x -I` + `audit-check` PASS, and SHA-256s.
