# Task: Stage M6b — Clean-Slate Fast Trainer, INT8 Exporter, & Verifier for `aletheia-harness-oracle` (w/ Ergo `ReLU²` Micro Sigmoid-MoE Arm!)

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher.
**STRICT HARDWARE GUARD:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=8`, `MKL_NUM_THREADS=8`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`. Keep `WEIGHTS=0` & `ELF=0` in `expedition/` (all weights/preds in `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/`). Zero raw `/home/` paths. Do NOT edit `build_oracle_corpus.py` or shared ledgers yet.

## ANTI-ORBIT & SCIENTIFIC RIGOR DIRECTIVE (<= 12 TURNS!)
1. Read `track-s254-aletheia-micromodels/m6_harness_oracle/dataset_manifest.json` + first 2 lines of `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/oracle_corpus.jsonl` in Turn 1 (dataset is ALREADY built!).
2. Ensure `test_build_oracle_corpus.py` (`0` bare `assert`s) exists and passes **`3x -I`** (checking strict `group_id` disjointness across splits, zero raw `/home/` paths, `B0_regex` miss on `disguised_h4`, deterministic rebuild).
3. Write ONE clean, pre-tensorized, vectorized `track-s254-aletheia-micromodels/m6_harness_oracle/train_harness_oracle.py` (`<= 320 lines`, `0` bare `assert`s) and run ONCE synchronously (`<= 60s` total CPU training!) comparing **4 models** on strictly group-disjoint held-out `test`:
   - **`B0_regex_rules`**: deterministic Tier-0 regex H4 + prompt-length/keyword rule baseline
   - **`B1_tfidf_linear`**: train-fit char 3–5 + word TF-IDF linear multi-task baseline (`task_lane`, `h4_ml_restricted`, `needs_batch_or_long_budget`)
   - **`B2_dense_mlp`**: parameter-matched dense GELU MLP (`~200K–450K` params, `batch_size=64`, `epochs=18`, 3 seeds `[42, 137, 2026]`)
   - **`M6_ergo_micro_moe`**: **Ergo-Inspired Micro Sigmoid-MoE** (`~250K–550K` params, `<= 2 MiB` INT8, `< 2 ms` CPU):
     - Non-gated **`ReLU²`** (`8` routed micro-experts, `top-2` sigmoid + `sqrt(2)` scale + aux-free `router_bias` + `1` shared `ReLU²` expert + per-expert output `RMSNorm`!)
     - Multi-task heads: `task_lane` (`5` classes), `h4_ml_restricted` (binary — **explicitly evaluated on BOTH overall AND `disguised_h4` slice!**), `needs_batch_or_long_budget` (binary — **explicitly evaluated on BOTH overall AND `has_measured_runtime=True` real-log slice!**), plus calibrated abstention (`CONFIDENT | UNCERTAIN`)!
   - Fit ALL vocabularies/scalers strictly on **`train` ONLY**! Compute EVERY metric from explicit ID-aligned dicts (`test_predictions_aligned.jsonl`)! Include same-architecture `R5` shuffled-label null fit strictly on `train`!
   - **Law-3 Honesty:** Promote whichever architecture genuinely wins `val` composite macro-F1 without test-peeking; report ALL 4 models + exact slice caveats transparently!

## Export (`<= 4 MiB` INT8), Safe CLI (`oracle_infer.py`), & Strict Verification (`3x -I` + `audit-check`)
- Export promoted model to `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/` (`model_int8.json` `<= 4 MiB`, `config.json`, `test_predictions_aligned.jsonl`, `SHA256SUMS` — pure JSON/safe INT8, ZERO `weights_only=False` pickle!).
- Write `track-s254-aletheia-micromodels/m6_harness_oracle/oracle_infer.py` (`--prompt-file <path>` or `--text <str>`, `O_NOFOLLOW` + SHA-256 load, emits strict JSON with `task_lane`, `h4_ml_restricted_prob`, `h4_advisory_flag` [explicitly documented as advisory backup behind Tier-0 deterministic H4!], `needs_batch_or_long_budget_prob`, `recommended_timeout_bucket`, `confidence`, `latency_ms`, `model_sha256`; `<= 5 ms` p99 CPU, `0` GPU!).
- Write `track-s254-aletheia-micromodels/m6_harness_oracle/test_harness_oracle.py` (`0` bare `assert`s) re-deriving ALL `STAGE_M6_VERDICT.json` metrics from `test_predictions_aligned.jsonl` (`<= 1e-4`), verifying INT8↔FP32 parity (`>= 98%`), `R5` shuffled-label null, `R5` corrupted-SHA fail-closed, live CLI smoke on a real prompt & disguised-H4 prompt, and `SHA256SUMS`!
- Run **`3x -I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_build_oracle_corpus.py` & `test_harness_oracle.py` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m6_harness_oracle --safety-scan` — ALL PASS!
- Write thorough, publication-grade `STAGE_M6_REPORT.md` (exact experimental setup, data provenance, full 4-model multi-seed table across `task_lane`, `h4` overall & `disguised_h4`, `needs_batch` overall & real-runtime slice, honest limitations & reproducibility SHAs) + `STAGE_M6_VERDICT.json` + `scratch/M6B_ORACLE_TRAIN_RECEIPT.md` (`<= 18 lines`, terse, zero bloat).
