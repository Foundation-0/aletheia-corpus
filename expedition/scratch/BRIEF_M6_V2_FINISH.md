# Task: Complete & Seal M6-v2 (`aletheia-harness-oracle`) From Current Directory State

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1` and `OMP_NUM_THREADS=4`. Zero raw user home paths (`$HOME/...` or relative paths only).
**Do NOT read or edit `build_oracle_corpus.py` (`44 KB`)** and do NOT edit `AUDIT_LOG.md` or `EXPERIMENTATION_QUEUE.md`.

## Immediate Steps
1. Check `ls -la "$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/"` and inspect what `train_harness_oracle.py` and `oracle_infer.py` currently contain (a prior run timed out mid-way while converging cleanly!). Build directly on whatever improvements are already on disk.
2. Ensure `train_harness_oracle.py` and `oracle_infer.py` close BOTH R1 blinded audit P1 findings (`$HOME/Projects/expedition/verification/reports/M6_BLIND_AUDIT_SUMMARY.md`):
   - Train compact, regularized models over the existing audited group-disjoint splits in `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/data/` (`539/124/166`): `B0_regex_rules`, `B1_tfidf_linear`, `B2_dense_mlp` (`d=48`), `M6_ergo_micro_moe` (`4` non-gated `ReLU^2` experts top-2 sigmoid + `sqrt(2)` + aux-free `router_bias` + shared expert + per-expert RMSNorm, `d=48`), and `R5_null` (3 seeds `42, 137, 2026`; use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=4`).
   - Features strictly `train`-fit (word + char 3-5gram TF-IDF + non-leaking prompt cues; class-balanced weighting for `h4_ml_restricted` and `disguised_h4`).
   - **Per-row INT8 quantization** so joint all-head `max_abs_err <= 0.05` and `label_agreement >= 0.98`.
   - **Sparse-indexed pure-Python `oracle_infer.py`** iterating only over nonzero input feature indices so `p50 < 2.0 ms` and `p99 < 5.0 ms` (pinning `config.json` & `model_*.json` SHA-256 against `SHA256SUMS` before parse).
   - **Honest `val`-only winner promotion** across `B1/B2/M6`; include explicit `"winner"` and `"promoted_model"` fields in `STAGE_M6_VERDICT.json`. Export FP32+INT8 artifacts, `config.json`, `test_predictions_aligned.jsonl`, and `SHA256SUMS` to `$HOME/hf-releases/aletheia-micromodels/m6-harness-oracle/`, and verify `sha256sum -c SHA256SUMS` PASSES!
3. Align `test_harness_oracle.py` cleanly (`0` bare `assert`s, `0` contradictions with `STAGE_M6_VERDICT.json`; if any stretch sub-gate still misses honestly after right-sizing, record honest `PARTIAL` with transparent Law-4 caveat and verify honesty in tests). Delete `.pytest_cache` and `__pycache__` in `m6_harness_oracle/`.
4. Run **3x `-I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `test_build_oracle_corpus.py` and `test_harness_oracle.py` -> ALL PASS!
5. Write publication-grade `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_REPORT.md` (`0` raw home paths) and verify `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle" --safety-scan` PASSES!
6. Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/M6_V2_SEAL_RECEIPT.md` with promoted winner, all test metrics vs B0/B1/B2/M6, INT8 size/parity, p50/p99 ms, `KG-1/2/3`, `3x -I` pass counts, `audit-check` PASS, and SHA-256 hashes.
