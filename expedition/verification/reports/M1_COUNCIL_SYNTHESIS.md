# M1 Council Synthesis — `aletheia-homing-cx` (EXP-Q122 / Track S254, Stage M1b)

Date: 2026-12-01 · CPU-only · Single-parser method: `scratch/m1_council_parse.py` (`python3 -I -B`) parsed the verdict + both blind audit logs and ran both mechanical checks exactly once. **No retraining, no edits to M1 code or OS scripts this session.** All paths below are relative to the expedition root.

Inputs: `track-s254-aletheia-micromodels/m1_homing_cx/STAGE_M1_VERDICT.json` (schema `m1-homing-cx-stage-m1b-v1`), `scratch/M1_BLIND_AUDIT_vibe.log`, `scratch/M1_BLIND_AUDIT_muse.log`, live `test_homing_cx.py` + `aletheia audit-check --safety-scan`.

---

## 1. Complete 4-model test table (as printed in the verdict)

Test split: 1,677 runs, 414 positives (24.7%), 20 `STALL_TIMEOUT` rows (0 stall positives in val). AUROC / F1 at each horizon:

| Model | params | t=4 | t=8 | t=12 | t=20 |
|---|---|---|---|---|---|
| `B0_heur` (weights [1,1,2,0]) | 4 | 0.6493 / 0.4764 | 0.6590 / 0.4779 | 0.6793 / 0.4370 | 0.7304 / 0.5109 |
| `B1_logreg` | 232 | 0.5625 / 0.4022 | 0.6133 / 0.3693 | 0.6226 / 0.3988 | 0.6577 / 0.4492 |
| `B2_gru` (seed 2026) ⚠️ INVALID | 20,481 | 0.4857 / 0.0000 | 0.4769 / 0.0000 | 0.4793 / 0.0000 | 0.5044 / 0.0000 |
| `CX_homing` (seed 2026) ⚠️ INVALID | 6,370 | 0.4557 / 0.0000 | 0.4674 / 0.0000 | 0.4847 / 0.0000 | 0.5386 / 0.0000 |

⚠️ **All `B2_gru` / `CX_homing` test-table, per-seed, and KG-2 numbers are INVALID** (muse P0-1, confirmed in code and by live test_11): `horizon_table` (`train_homing_cx.py:244-249`, call site `:417`) feeds **raw** `arr["test"]["X"]` to nets trained/validated on standardized `Xs`. The stall slice (`:418-420`) correctly uses `Xs["test"]` — hence the internal contradiction stall recall 0.5 vs table recall 0.0. Corrected standardized fixture (muse): **GRU t8/t20 AUROC = 0.7333 / 0.7954, recall 0.49 / 0.62**. Independent corroboration: live test_11 ΔAUROC = 0.2564402675938357 ⇒ live t8 = 0.4768906 + 0.2564403 = **0.7333308**, matching the fixture.

`STALL_TIMEOUT` slice (n=20; recall@t8 / recall@t20 / stall-vs-rest AUROC@t20; computed on the standardized path, hence valid):

| Model | rec@t8 | rec@t20 | AUROC@t20 | mean_p t8/t20 |
|---|---|---|---|---|
| `B0_heur` | 0.80 | 0.85 | 0.7789 | 64.75 / 121.10 (unbounded score) |
| `B1_logreg` | 0.50 | 0.30 | 0.4138 | 0.3993 / 0.2740 |
| `B2_gru` | 0.50 | 0.50 | 0.6315 | 0.4039 / 0.3774 |
| `CX_homing` | 0.10 | 0.05 | 0.2435 | 0.1193 / 0.1566 |

Multi-seed context: B2 t8 seed mean 0.5009 ± 0.0171, CX 0.4701 ± 0.0101 (as-printed, invalid path). Val mean AUROC (standardized, valid): B2 seeds 42/137/2026 = 0.6969 / 0.7138 / **0.7253**; CX = 0.6592 / 0.6808 / 0.6936. Promotion (Law-3, max val mean, tiebreak val t8): **B2_gru seed 2026**, val mean 0.7253, val t8 0.7053 — genuine val winner, no cherry-picking (both audits agree). Shuffled-label null (CX seed 42, standardized path): t4 0.4575 / t8 0.4616, collapses — a valid R5 control on the *null* model, **not** evidence that the properly-trained net lacks signal.

Calibration (val-only): band p∈[0.3,0.7] ↔ s∈[−0.7548,0.6958], abstain 15.12%, acc-outside-band 0.8903. Chronology: train_ts_max 1795716820 < val_ts_min 1795716869; val_ts_max 1795836497 < test_ts_min 1795836559 (strict gaps; run_id-disjoint).

## 2. Kill-gate verdicts (exact)

- **KG-1: PASS.** 8,382 runs (5,448/1,257/1,677), 1,528 train positives ≥ 30 floor; ts-ordered disjoint splits, `run_id_disjoint=true`, `chronological_leak_free=true`. (P2 caveat: split gate uses `<=` at the boundary, `train_homing_cx.py:110-111`; actual data has strict ts gaps, so no realized leak.)
- **KG-2: FAIL (as recorded) — but the comparison itself is contaminated.** Gate: early-prefix (≤40%) AUROC ≥ null + 0.05. Promoted t4 0.48566 / t8 0.47689 vs null t4 0.60887 / t8 0.62883 ⇒ lift **−0.12320 / −0.15194**. Two defects invalidate both sides: (a) promoted AUROC scored on raw features (P0-1); (b) the null is a per-feature max AUROC fit **on test** with direction flip `max(a, 1−a)` (`train_homing_cx.py:444-452`, muse P1) — test-peeking that inflates the null — and the shuffled component is CX-seed42 while the promoted model is GRU (arch-mismatched). With the corrected fixture (t8 0.7333) and a val-fit null, KG-2 would likely PASS (muse); must be re-adjudicated, not assumed.
- **KG-3: FAIL on latency; size PASS; parity gate met at export but now stale.** Exact gate (`train_homing_cx.py:538`): `int8_bytes ≤ 1,048,576 ∧ p95 < 2.0 ms ∧ p99 ≤ 2.0 ms`. Size: 88,816 B = **86.734 KiB = 0.0847 MiB** (total export 0.1657 MiB) ⇒ PASS. Latency (pure-stdlib, n=300): **p50 8.198 / p95 8.539 / p99 9.509 ms** ⇒ p95 gate (`<2.0`, `:543`) fails ~4.3×. Parity at export: max_abs_err **0.006593668854504575** (score err 0.01318733770900915, n=50) ≤ 0.02 ⇒ gate met **then**; live engine now diverges (§4).
- **KG-4: PASS (advisory only).** Footer stripped, R5 suffix-mutation prefix causality, 0 raw-path emissions, 0 Tier-0 bypasses; Tier-0 timeout/turn guards remain the sole accept authority.

Promoted artifact manifest: `homing_cx_fp32.pt` SHA-256 `68c0305f…bd8d8`, `homing_cx_int8.json` SHA-256 `dd63d2c6…fcab0`, 20,481 params, seed 2026, arch gru.

## 3. Independent blind audits

### vibe (`zai-glm-5-3-flash-vibe-free`, read-only) — **AUDIT_VERDICT: CONDITIONAL**
Verified leakage controls, Law-3 promotion, SO(2)/INT8 math, fail-closed loading; reproduced the 4-model table and stall slice exactly. Defects (all P2, no P0/P1):
1. **P2** `test_homing_cx.py:191-197` — test_13_promoted_recall_at_fpr_cap is tautological (asserts only 0≤r≤1 and FPR≤cap-by-construction); cannot fail despite docstring claiming STALL recall@FPR≤10% coverage.
2. **P2** `train_homing_cx.py:110-111` — chronology gate uses `<=` at split boundary (equal-ts cross-split runs not excluded; run_id-disjoint still enforced).
3. **P2** train-side SO(2)/quantize equations live in `homing_model.py` (outside the mandated 5-file set); train↔infer equivalence bounded only by parity 0.00659 + tests 06-08, not line-level diff.

### muse (`muse-wonder-full-1.0`, read + bash) — **AUDIT_VERDICT: FAIL**
Confirmed leakage/causality hygiene, SO(2) math, stdlib-only/O_NOFOLLOW/SHA fail-closed, REPORT≡VERDICT for B0/B1. Defects:
1. **P0** `train_homing_cx.py:245,417` — `horizon_table` feeds raw `arr[test][X]` to standardized-trained nets ⇒ all B2/CX test_table/per-seed/KG-2 numbers garbage; corrected fixture GRU t8/t20 = 0.7333/0.7954 (recall 0.49/0.62); stall-vs-table recall contradiction (0.5 vs 0.0) is the signature.
2. **P0** `test_homing_cx.py:122` — suite as-shipped FAILS 4/15 under `-I -S -B` (test_06/07/08 parity, test_11 ΔAUROC 0.256); live stdlib diverges from stored parity refs (score err 0.0230 > 0.02; INT8 ref drift 0.0065); verdict parity/latency stale vs current `homing_infer.py`.
3. **P1** `train_homing_cx.py:448` — KG-2 per-feature null fit ON TEST (inflates null to 0.609/0.629); shuffled null is CX-seed42 vs promoted GRU (mismatched).
4. **P1** exported INT8 artifact is GRU; SO(2) `forward_cx` (`homing_infer.py:305`) never exercised by artifact/parity/tests (hardcoded `gru`, `test_homing_cx.py:79`) — CX parity claim unproven.
5. **P2** `test_homing_cx.py:192` — test_13 tautology; test_10 only re-scores stored fixture (no live retrain); R5 SHA/prefix/footer tests 04/09/15 are real.
6. **P2** `train_homing_cx.py:231` — B0 unbounded score (mean 121.1) fed to Brier ⇒ 508/1800 meaningless as probability metric; `homing_infer.py:275` manifest itself unverified (no SHA256SUMS check).

**Council resolution:** the audits disagree (CONDITIONAL vs FAIL); the live mechanical run adjudicates for **muse**. vibe's read-only pass missed the raw-feature evaluation bug and the post-export engine drift. Both audits' hygiene/math findings agree and stand.

## 4. Mechanical status (live, this session, exact)

- `python3 -I -B track-s254-aletheia-micromodels/m1_homing_cx/test_homing_cx.py` → **exit 1, Ran 15 tests in 1.002s, FAILED (failures=4)**:
  - test_06_parity_fp32_probability: |live − stored| = 0.0049134406111321915 > 1e-6
  - test_07_parity_fp32_score: 0.023014218931273533 > 0.02 (PARITY_GATE)
  - test_08_stdlib_reproduces_int8_reference: |got − ref| = 0.006473164340551396 > 1e-4
  - test_11_live_auroc_matches_verdict: |live − verdict| = 0.2564402675938357 > 1e-6
  - 11/15 PASS incl. genuine R5 controls 04/05 (corruption/truncation fail-closed), 09 (prefix causality), 10 (shuffled null), 12 (stall integrity), 14 (no raw paths), 15 (footer invariance).
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check track-s254-aletheia-micromodels/m1_homing_cx --safety-scan` → **exit 0, status=PASS**: 11 files scanned (7 py / 3 json), 0 leaks, 0 bare asserts, 0 syntax/JSON errors, 0 safety findings, 0 symlinks; 1 unseeded-RNG warning.
- **Drift provenance (stat):** `homing_infer.py` mtime 13:18:53 > `test_homing_cx.py` 13:15:35 > `STAGE_M1_VERDICT.json` 13:10:42 (2026-12-01). The inference engine was edited **after** the verdict/parity export — user-owned change, untouched this session; it explains tests 06/07/08 and means the verdict's parity/latency figures describe a superseded engine.

## 5. Law-2 Diagnosis: **REPAIRABLE_M1_V2** (prototype friction, not structural obstruction)

The apparent "learned nets at chance, heuristic near Bayes limit on static bins" reading is an **evaluation artifact**, not a structural ceiling:

1. The chance-level B2/CX test AUROCs were produced by a standardization mismatch (raw X into standardized-trained nets) — confirmed at `train_homing_cx.py:244-249,417` and by live test_11 (Δ = 0.2564403 ⇒ live t8 0.7333308).
2. On the correct standardized path the same GRU scores **t8 0.7333 / t20 0.7954** — beating `B0_heur` by +0.074 / +0.065 AUROC. Real transferable signal exists; the heuristic is *not* near the achievable limit.
3. Val AUROCs 0.697–0.725 (standardized, valid) already showed learning; the val→test "collapse" was confined to the broken test path. The stall slice (standardized) never collapsed (GRU recall 0.5, AUROC 0.6315).
4. The shuffled-null collapse (0.4616) is a valid control on the *label-permuted* model only; it cannot support an obstruction claim for the properly-trained net.
5. The KG-2 FAIL is doubly contaminated (invalid promoted score + test-fit, arch-mismatched null), so no honest gate failure evidence remains on the signal side.
6. Genuinely repairable friction that remains: **KG-3 latency** (p95 8.539 / p99 9.509 ms vs <2.0/≤2.0 ms gate — pure-stdlib GRU unroll cost), **post-export parity drift** in `homing_infer.py`, unproven CX parity, and the tautological test_13.

**Exact M1-v2 fix list (no new telemetry required):**
1. Standardize the neural test path: pass `Xs["test"]` through `horizon_table` (fix call site `train_homing_cx.py:417` or the function), keeping scaler train-only fit; regenerate `test_table`, `per_seed`, KG-2.
2. Refit the KG-2 per-feature null on **val only**, arch-matched to the promoted model; keep the shuffled-label null as R5; re-adjudicate KG-2.
3. Reconcile `homing_infer.py` drift: re-export INT8/FP32 + parity refs against the current engine (or restore the intended engine), rerun suite to 15/15 with parity ≤ 0.02 and ref drift ≤ 1e-4.
4. Latency: adopt CX (6,370 params) once its parity is proven, or shrink/optimize the GRU stdlib unroll to hit p95 < 2.0 / p99 ≤ 2.0 ms; re-measure n=300.
5. Replace test_13 with a real recall-floor-at-FPR-cap assertion; scope test_10 as fixture-only or make it live; add manifest SHA256SUMS verification; clamp/calibrate B0 before Brier (or drop B0 Brier).
6. Regenerate `STAGE_M1_REPORT.md` + verdict; until then the as-printed B2/CX test columns, KG-2, and KG-3 parity/latency must not be quoted as current.

**Falsification condition:** only if the standardized re-evaluation *still* collapses to chance against a val-fit, arch-matched null would the verdict flip to `HONEST_FALSIFIED_OBSTRUCTION` (static-bin telemetry insufficient ⇒ real timestamp/delta-t or token-level telemetry needed). Current evidence points the opposite way.

## 6. Disposition

M1 remains **unpromoted / advisory-only**; Tier-0 Lean kernel + timeout/turn guards stay the sole accept authority. The promoted GRU artifact is intact and SHA-pinned, but its published test metrics and KG-2/KG-3 parity/latency are stale or invalid pending M1-v2. No M1 code, weights, or OS scripts were modified this session; the post-export `homing_infer.py` change is preserved as user-owned work.
