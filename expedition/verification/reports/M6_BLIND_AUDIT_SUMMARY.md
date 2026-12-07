# M6 (`aletheia-harness-oracle`) R1 Blinded Audit Summary

- **Source Log:** `$HOME/Projects/expedition/scratch/M6_BLIND_AUDIT_vibe.log` (`sha256:215f35ff2ea4f2f5`, `141918 B`, fmt=`json_array`)
- **Verdict JSON:** `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m6_harness_oracle/STAGE_M6_VERDICT.json` (`sha256:bb4b1dd2063a7899`)
- **Extracted Verdict Line:** `CONDITIONAL`
- **Tag Mentions:** `P0=0 P1=2 P2=1`

## M6 Verdict Snapshot

```json
{
  "conf_tau": 0.6,
  "corpus_sha256": "cc0ced34a6fbd7eeeb1cd73c5407f56121d6a20e4b3c5e88318115de6db1efb5",
  "generated_utc": "2026-12-01T21:40:36Z",
  "int8_fp32": {
    "label_agreement": 1.0,
    "max_abs_err": 0.23263001441955566
  },
  "int8_mib": 0.5316572189331055,
  "kg": {
    "KG-1": {
      "budget_f1_lift_vs_b0": 0.10095154845154841,
      "disguised_recall_gt_b0": false,
      "h4_f1_lift_vs_b0": 0.18702275025278048,
      "h4_lift_ge_0.05": true,
      "lane_f1_lift_vs_b0": -0.23000536457061954,
      "lane_lift_ge_0.05": false,
      "pass": false,
      "promoted_beats_b0_val": true
    },
    "KG-2": {
      "agreement_ge_0.98": true,
      "gpu": 0,
      "int8_le_4mib": true,
      "int8_mib": 0.5316572189331055,
      "label_agreement": 1.0,
      "m6_int8_le_2mib": true,
      "max_abs_err": 0.23263001441955566,
      "p99_lt_5ms": false,
      "p99_ms": 33.397358359070495,
      "pass": false,
      "train_le_60s": true,
      "train_wall_seconds": 9.84
    },
    "KG-3": {
      "b0_manifest_replication_exact": true,
      "cli_smoke_verified_by": "test_harness_oracle.py",
      "corpus_sha_verified": true,
      "corrupted_sha_fail_closed": true,
      "group_disjoint_verified": true,
      "null_arch": "M6_ergo_micro_moe",
      "null_collapses": true,
      "null_composite": 0.3615425309958489,
      "pass": true
    }
  },
  "latency_ms": {
    "p50": 18.960149012855254,
    "p99": 33.397358359070495
  },
  "metric_definitions": "macro_f1 over all classes (zero-support=0); auroc rank statistic (0.5 if single-class slice); h4 disguised slice: recall+mean prob (all 26 pinned test, label=1); budget measured slice: n tiny, see report; confidence: min of 3 head max-probs >= conf_tau -> CONFIDENT (tau fit on TRAIN promoted probs vs all-3-correct); B0 probs one-hot; every metric re-derivable from this ID-aligned file",
  "models": {
    "B0_regex_rules": {
      "confidence": {
        "abstention_macro_f1": 0.2314814814814815,
        "coverage_all_correct_accuracy": 0.30120481927710846,
        "tau": 0.6,
        "uncertain_frac": 0.0
      },
      "h4_ml_restricted": {
        "accuracy": 0.6204819277108434,
        "auroc": 0.6549647473560517,
        "disguised_h4_slice": {
          "mean_prob": 0.0,
          "n": 26,
          "recall": 0.0
        },
        "macro_f1": 0.5958260869565218,
        "precision": 0.93939393939393
```

## Full Extracted Auditor Report

All five files read. Audit complete — checklist items verified against the shipped verdict and code.

```
AUDIT_VERDICT: CONDITIONAL

1) Leakage/promotion CLEAN: group_id disjointness fail-closed across all split pairs (train_harness_oracle.py load_corpus; test_17; 539/124/166=829, 459 groups); vocab/IDF/num-scalers fit on train only (tensorize); promotion val-only argmax over B0/B1/B2x3seeds/M6x3seeds -> M6:seed137 (0.741125); R5 null same-arch, train-only shuffled labels, collapses (0.3615 < 0.6297-0.10).
2) Metrics CLEAN: test_08/09 re-derive ID-aligned preds from shipped INT8+FP32 <=1e-4; test_11 recomputes all verdict metrics incl. disguised_h4 (n=26) and measured-runtime (n=2, flagged tiny) slices from test_predictions_aligned.jsonl.
3) Safety CLEAN: oracle_infer.py load_verified pins config.json SHA-256 vs SHA256SUMS; load_model pins model SHA vs config AND SHA256SUMS + meta; O_NOFOLLOW + capped reads; zero torch.load/weights_only=False; advisory-only vs Tier-0 deterministic H4 documented; 0 bare asserts; 0 raw /home/ paths.

4-model test macro-F1 (task_lane / h4_disguised_recall / needs_batch):
B0 0.6730 / 0.0 / 0.5622 | B1 0.4787 / 0.0385 / 0.6546 | B2 0.4213 / 0.0 / 0.6471 | M6 0.4430 / 0.0 / 0.6631
Promoted M6_ergo_micro_moe seed 137: 329489 params, val 0.741125; INT8 0.5317 MiB, label_agreement 1.0, max_abs_err 0.2326; p50 18.96 ms, p99 33.40 ms; KG-1 FAIL, KG-2 FAIL, KG-3 PASS.

DEFECTS:
- P1 STAGE_M6_VERDICT.json:18,31 — KG-1/KG-2 pass=false (lane lift -0.230, disguised recall 0.0, p99 33.40ms >= 5ms): promoted model fails its own stage gates; fix: withhold stage PASS / retrain or re-gate before promotion.
- P1 test_harness_oracle.py:296 (test_14 assertTrue kg["pass"]), :314 (test_15 recall>0.0), :225 (test_10 max_abs_err<=0.05) contradict shipped verdict (recall 0.0, err 0.2326): suite cannot pass as shipped; fix: align assertions with verdict or re-run pipeline.
- P2 train_harness_oracle.py:~386 — dead first calibrate_conf(..., np.ones(...)) call overwritten on next line; fix: delete.
```
