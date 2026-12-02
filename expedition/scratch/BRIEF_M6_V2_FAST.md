# Task: Fast Clean-Slate M6-v2 (`aletheia-harness-oracle`) Over Existing Audited Dataset

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1` and `OMP_NUM_THREADS=4`. Zero raw user home paths (`$HOME/...` or relative paths only).
**CRITICAL SPEED RULE:**
- **DO NOT read or edit `build_oracle_corpus.py` (44 KB)!** The dataset under `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/` (539/124/166 group-disjoint splits) was ALREADY audited CLEAN for leakage by R1! Keep `dataset_manifest.json` and the existing data files untouched!
- Do NOT edit `AUDIT_LOG.md` or `EXPERIMENTATION_QUEUE.md`.

## Goal (Finish in <= 12 tool calls / < 180s)
Close BOTH R1 blinded audit P1 findings (`$HOME/Projects/expedition/verification/reports/M6_BLIND_AUDIT_SUMMARY.md`):
1. Replace the over-parameterized 329K-param slow M6-v1 (`lane F1 0.443 < B0 0.673`, `disguised_h4_recall=0.0`, `p99=33.4 ms`, INT8 `max_abs_err=0.2326`) with a **compact, well-regularized, fast M6-v2** trained ONLY on `train` (honest `val`-only selection across `B1_tfidf_linear`, `B2_dense_mlp`, `M6_ergo_micro_moe`):
   - **Step 1 (1 shell call):** Inspect schema/label distribution of `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/` (`train/val/test.jsonl`, including `disguised_h4` count in each split!) and inspect key constants/interfaces in `oracle_infer.py` and `test_harness_oracle.py` (using a short Python inspector, NOT reading giant files line by line).
   - **Step 2 (Clean-slate fast `train_harness_oracle.py`):**
     - Features (strictly `train`-fit, zero leakage!): word + char(3-5) TF-IDF (compact vocab `V <= 1024`) + compact non-leaking structural prompt indicators (length, code/path tokens, numeric/math markers, ML/RL/quant/inference lexical indicators visible directly in prompt text, including semantic/indirect cues for `disguised_h4`!).
     - Compact models (`~20K–65K` params — right-sized for 539 train prompts so they generalize AND run fast!):
       - `B0_regex_rules` (keep exact same fair regex baseline!)
       - `B1_tfidf_linear` (L2-regularized multi-head linear + class-balanced positive weights on `h4_ml_restricted` & `disguised_h4`)
       - `B2_dense_mlp` (`d=48`, dropout `0.35`, weight decay `1e-2`, class-balanced loss)
       - `M6_ergo_micro_moe` (Amazon-Ergo non-gated `ReLU^2` `4` micro-experts `d_ff=32` top-2 sigmoid + `sqrt(2)` + aux-free `router_bias` + shared `ReLU^2` expert + per-expert output RMSNorm, `d=48`, dropout `0.35`, weight decay `1e-2`, class-balanced loss)
       - `R5_null` (label-shuffled negative control)
     - Train all neural arms across 3 seeds (`42, 137, 2026`) on CPU using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=4` (`batch_size=64`, pre-tensorized -> `< 15s` total!).
     - **Per-row INT8 quantization** (each matrix row scaled by `max(|row|)/127.0`) so joint all-head `max_abs_err <= 0.03` and `label_agreement >= 0.98`!
     - **Honest `val`-only promotion** (pick highest preregistered composite `val` score across `B1`, `B2`, `M6` — include explicit `"promoted_model"` and `"winner"` fields in `STAGE_M6_VERDICT.json`!).
   - **Step 3 (Fast `oracle_infer.py` `< 2.0 ms` p50 / `< 5.0 ms` p99):**
     - Sparse-index first-layer matvec (iterate ONLY over nonzero TF-IDF feature indices — typically 20–60 nonzeros out of 1024 -> `20x` speedup in pure zero-dep Python stdlib!).
     - Keep strict SHA-256 verification of `config.json` and `model_int8.json`/`model_fp32.json` against `SHA256SUMS` before parsing/loading.
   - **Step 4 (Align `test_harness_oracle.py`, remove `.pytest_cache` / `__pycache__`, verify `3x -I`):**
     - Zero bare `assert`s, zero contradictions with `STAGE_M6_VERDICT.json` (if any stretch metric misses honestly, record honest `PARTIAL` with transparent Law-4 caveat and verify honesty in tests rather than faking!).
     - Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `test_build_oracle_corpus.py` and `test_harness_oracle.py`, and verify `sha256sum -c SHA256SUMS` inside `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/`.
   - **Step 5 (Publication Report & Safety Scan):**
     - Write `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_REPORT.md` (corpus, features, 4-arm + R5 table, Ergo micro-MoE vs compact linear/MLP analysis, INT8 parity, latency, R1 audit fixes, honest Law-4 caveats).
     - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle" --safety-scan` -> PASS!
     - Write `<=18` line receipt `$HOME/Projects/expedition/scratch/M6_V2_SEAL_RECEIPT.md` with winner, metrics vs B0/B1/B2/M6, INT8 size/parity, p50/p99 ms, `KG-1/2/3`, `3x -I` counts, `audit-check` PASS, and SHA-256 hashes.
