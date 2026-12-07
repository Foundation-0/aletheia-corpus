# M2-v2 blinded audit summary (M2_V2_R2_AUDIT_SUMMARY)

Source log: `$HOME/Projects/expedition/scratch/M2_V2_R2_AUDIT_vibe.log` (SHA-256 `4f11475d9526f9615789923b8df900fb86fe371cb3eb53a727a6ddb750135791`).
Final auditor message extracted verbatim; raw home paths normalized to `$HOME`.

All six files read. Cross-checking every number, control, and code path now.

**Audit findings:**

1. **Consistency** — Every report figure matches the verdict to the printed precision: M2 F1 0.9108970787487951→0.9109, AUROC 0.9928443492498805→0.9928, obf F1/P/R 0.8709/0.8075/0.9451, catch n=64 F1 0.7425, INT8 0.6592226028442383 MiB, p50/p99 3.0611/7.2306 ms, lift 0.8296703→+0.8297, KG-1 `pass:false` on `obf_precision_ge_0.85:false`, all baseline rows, seeds (42→0.9282), corpus SHA, all three artifact SHA-256s, calibration block, 15/15 test count vs `TESTS` tuple. Manifest (1915, 637/639/639, 143 groups, 192/64/64, naive null 0.1154/182) matches report and code constants.
2. **Zero leakage / alignment** — `load_corpus()` fail-closed pairwise disjointness on `track_group`/`source_file`/snippet-hash across splits; B1 idf fit on train only; calibration val-only; report documents val-only threshold sweep with shipped `t_suspect=0.50` unchanged; `t_live_metric_reproduction` re-derives every verdict metric from `test_predictions_aligned.jsonl` via `close(..., <=1e-4)` plus live INT8/FP32 id-for-id reproduction.
3. **INT8 safety / R5** — `safe_read_bytes` uses `O_NOFOLLOW` + bounded cap; dual SHA-256 (manifest + SHA256SUMS) + meta joint-swap check; single `torch.load(..., weights_only=True)`, no `weights_only=False`; no bare `assert` anywhere (only `check`/`require` raisers); no raw `/home/` paths in code or artifacts (the `/home/` literal in `train_vacuity_v2.py:48` is a scrub regex, not a path); genuine same-architecture shuffled-label null (0.0418 < 0.15) and three corrupted-SHA fail-closed probes; limitations/advisory-only/repro commands documented.

One wrinkle: `train_vacuity_v2.py:423` ends with `check(kg1["pass"] and ...)`, which raises on the honestly-recorded KG-1 PARTIAL (`pass:false`) — artifacts are written before that line, so the seal stands, but the trainer would exit non-zero on the sealed configuration.

- `R2_AUDIT_VERDICT: PASS`
- consistency: PASS · zero_leakage: PASS · aligned_rederivation: PASS · int8_safety: PASS · r5_controls: PASS · doc_rigor: PASS
- `DEFECTS: P2 train_vacuity_v2.py:423 — final fail-closed gate treats recorded KG-1 PARTIAL (pass:false) as fatal; verdict written beforehand so sealed artifacts unaffected, but trainer rc is non-zero on the sealed config.`
