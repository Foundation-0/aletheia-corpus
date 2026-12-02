# M6-v2 (aletheia-harness-oracle) R2 Blinded Audit

- Source log: `$HOME/Projects/expedition/scratch/M6_V2_R2_AUDIT_vibe_360.log` (`sha256:2b79cfb8a1babeed`)

R2_AUDIT_VERDICT: **CONDITIONAL**

All four checklist areas are substantively sound; two report-vs-verdict numeric drifts (both P2, neither affects any gate) prevent a clean PASS.

1. **Zero Leakage & Honest Val-Only Promotion — PASS.** `load_corpus` fail-closed checks pairwise `group_id` disjointness of train/val/test against the manifest; `fit_features` (vocab, chi2, IDF, cue mean/std) runs strictly on `splits["train"]`; `tau` fit on train promoted probs; winner `B2_dense_mlp` (seed 42, val 0.8106) promoted by val-only 3-head argmax over B0/B1/B2×3/M6×3 with zero test selection; R5 null shuffles train labels only with `use_val_select=False`.
2. **Joint All-Head INT8 Parity & Latency — PASS.** Genuine per-output-row symmetric INT8 (dim=-1) on all 2D+ weights across all three heads, biases/RMSNorm/router_bias FP32; verdict shows `label_agreement=1.0`, `max_abs_err=0.014547 ≤ 0.05`, `task_lane_f1_diff=0.0 ≤ 0.01`, p50 0.4257 ms / p99 1.3367 ms (< 2/< 5). `oracle_infer.py` is stdlib-only with pre-parse SHA-256 of `config.json` + all `model_*.json` vs `SHA256SUMS`, meta/config cross-checks, and fail-closed tamper handling. R1 contradictions (parity 0.2326, p99 33.4 ms) are closed.
3. **Test Suite Integrity & R1 Closure — PASS.** No bare asserts (enforced by test_24); tests independently re-derive ID-aligned metrics from shipped INT8/FP32 artifacts (test_08–11), recompute KG-1/2/3 with zero drift, assert KG-2/KG-3 MUST PASS but leave KG-1 honestly free to fail; verdict `status=PARTIAL` with `law4_caveat` is fully consistent with test_14's expectations and with KG-1 `lane_lift_ge_0.05=false` (+0.0063 < +0.05).
4. **Report Consistency & Safety Hygiene — CONDITIONAL.** KG caveat disclosed without spin; `$HOME` placeholders only, no raw home paths/secrets, CLI redaction verified. But two numbers in `STAGE_M6_REPORT.md` do not match `STAGE_M6_VERDICT.json` verbatim, violating checklist item 4.

DEFECTS:
1. `STAGE_M6_REPORT.md:63` — states `train_wall_seconds = 8.13 s`; verdict `train_wall_seconds = 7.606534049991751`. Severity **P2** (both pass the ≤60 s gate; reporting drift only).
2. `STAGE_M6_REPORT.md:17` — states latency `max = 3.2051 ms`; verdict `latency_ms.max = 1.4719540195073932`. Severity **P2** (cosmetic; p50/p99 match verbatim).
3. `oracle_infer.py:470-473` — CLI reports `p50` and `p99` both as the mean per-prompt time (`each_ms`), so multi-prompt CLI output is not a true percentile; authentic p50/p99 exist only in `train_main`/tests. Severity **P2** (cosmetic; does not affect KG-2, which is measured live).
