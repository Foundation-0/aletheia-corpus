# Task: Blinded Independent Adversarial Audit — M6 (`aletheia-harness-oracle`)

Use ONLY parallel `read_file` calls (never bash/write tools). Read the files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/`:
1. `STAGE_M6_VERDICT.json`
2. `train_harness_oracle.py`
3. `oracle_infer.py`
4. `test_harness_oracle.py`
5. `dataset_manifest.json` (lines 1–80)

## Adversarial Scientific Rigor Audit Checklist
1. **Zero Leakage & Honest Promotion:** Verify strict `group_id` disjointness across `train`/`val`/`test`, train-only vocab/scalers, honest `val`-only promotion across `B0_regex_rules`, `B1_tfidf_linear`, `B2_dense_mlp`, and `M6_ergo_micro_moe`, and valid same-architecture `R5` shuffled-label null fit strictly on `train`.
2. **Exact Aligned Metrics & Slice Honesty:** Check `task_lane`, `h4_ml_restricted` (overall & `disguised_h4` slice), and `needs_batch_or_long_budget` (overall & real-runtime slice) in `STAGE_M6_VERDICT.json`, verifying exact aligned re-derivation (`<= 1e-4`) from `test_predictions_aligned.jsonl` inside `test_harness_oracle.py`.
3. **INT8 Safety, Config SHA Pinning, & Code Hygiene:** Verify `oracle_infer.py` checks BOTH `config.json` and model SHA-256 against `SHA256SUMS` with `O_NOFOLLOW` (zero `weights_only=False`), explicitly documents advisory-only backup behind Tier-0 deterministic H4, zero bare `assert`s, zero raw `/home/` paths.

## Required Output (<= 15 terse lines)
End with:
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact 4-model test summary (`task_lane`, `h4_disguised`, `needs_batch`) + promoted params / INT8 MiB / p50-p99 ms / `KG-1..KG-3`
- Explicit list of ALL P0/P1/P2 defects (`file:line` + 1-line fix) or `DEFECTS: NONE`.
