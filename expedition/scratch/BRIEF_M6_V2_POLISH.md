# Task: Targeted 4-Turn M6-v2 Quantization/Latency Fix & Seal (`m6_harness_oracle/`)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1` and `OMP_NUM_THREADS=4`. Zero raw user home paths (`$HOME/...` or relative paths only).
**Do NOT read or edit `build_oracle_corpus.py`, `AUDIT_LOG.md`, or `EXPERIMENTATION_QUEUE.md`.**

## Exact Bugs Identified in Current M6-v2 (`STAGE_M6_VERDICT.json` `48fc93410ed0`)
1. **INT8 Quantization Parity Bug:** `M6_ergo_micro_moe` FP32 got `task_lane=0.4582`, while `M6_ergo_micro_moe_int8` dropped to **`0.2887`** (`max_abs_err=0.0644`, while `label_agreement=1.0` only checked one head!).
   - Fix per-row INT8 quantization + dequantization in `train_harness_oracle.py` and `oracle_infer.py` so **ALL heads** (task_lane, h4_ml_restricted, needs_batch_or_long_budget) achieve `max_abs_err <= 0.03` and `label_agreement >= 0.98` and INT8 `task_lane` matches FP32 within `<= 0.01`!
2. **Latency > 5 ms (`p50=9.15 ms, p99=31.77 ms`):**
   - Speed up `oracle_infer.py` to **`p50 < 2.0 ms, p99 < 5.0 ms`** in zero-dep Python stdlib (optimize feature extraction + sparse-index first linear layer over nonzero indices only, avoiding O(V*d) dense loops over zeros! Or compile a tiny zero-UB C11 `.so` into `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/` if pure Python still exceeds 5 ms p99).
3. **Honest `task_lane` & `disguised_h4` Evaluation + Clean Tests:**
   - Check why `B0_regex_rules` (`0.684`) beats neural (`0.458`) on `task_lane` and why `disguised_h4_recall == 0.0` (check if rare keywords are dropped by `min_df` or if `task_lane` labels are regex-derived; do NOT peek at `test`!). If `B1_tfidf_linear` or `B2_dense_mlp` beats `M6_ergo_micro_moe` on `val`, promote the honest `val` winner; if `B0_regex` still beats all ML arms on `task_lane` honestly, record honest `KG-1 = PARTIAL` with explicit Law-4 disclosure (hybrid Tier-0 regex for `task_lane` + neural lift `+0.19` on `h4` & `+0.13` on `needs_batch`).
   - Re-run fast training (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=4`), export FP32+INT8+`config.json`+`test_predictions_aligned.jsonl`+`SHA256SUMS` to `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/`, verify `sha256sum -c SHA256SUMS` PASS.
   - Align `test_harness_oracle.py` (`0` bare `assert`s, `0` contradictions with `STAGE_M6_VERDICT.json`, verifying ALL-head INT8 parity `<= 0.05` and `p99 < 5.0 ms`), delete `.pytest_cache`/`__pycache__`, and pass **3x `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `test_build_oracle_corpus.py` and `test_harness_oracle.py`!
4. **Publication Report & Safety Scan:**
   - Write `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_REPORT.md` (`0` raw home paths, honest Law-4 caveats).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle" --safety-scan` -> PASS!
   - Write `<=18` line receipt `$HOME/Projects/expedition/scratch/M6_V2_SEAL_RECEIPT.md` with winner, full metrics vs B0/B1/B2/M6 (FP32 & INT8!), INT8 size/parity, p50/p99 ms, `KG-1/2/3`, `3x -I` counts, `audit-check` PASS, and SHA-256 hashes.
