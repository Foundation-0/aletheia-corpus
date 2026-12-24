# LPI-239 | Tidepool v2.3 controlled pilot audit

**NO_GO_WITH_NEXT_PEEL**. Seed 23901, four pinned CPU workers, 30 seconds per arm. Per the v2.3 task hygiene, the host resource guard (`--exec --min-mem-gib 10 --timeout-seconds 360`) wrapped ONLY the three final 30 s-per-arm controlled pilot invocations; the self-test and both frozen diagnostics runs executed unguarded. The primary arm is Final_95 (`--v23 --beta2 .95`); the controls AR_final and MDLM_final ran with no variant flags and the exact v2.1 final settings (`--lr-mult 4 --beta2 .999`). The 220-second run was withheld. G4 flipped from FAIL (v2.2) to PASS; G3 and G6 hold; G1, G2, G5 and the residual qualification still fail.

## Gate summary (v2.3, primary arm Final_95)

| Gate | Result | Passed / tested | Failed clauses |
|---|---|---:|---|
| G1 | FAIL | 5/6 | v2.3 rate / AR (0.790 < 1) |
| G2 | FAIL | 5/10 | BPB vs controls, BPB vs previous locked limit, 16 accuracy vs controls, 32 accuracy floor, 32 accuracy vs controls |
| G3 | PASS | 25/25 | None |
| G4 | PASS | 13/13 | None (v2.2 failed the KL fixed strict threshold) |
| G5 | FAIL | 21/25 | easy scan 2 (117 < 128), certified accuracy (0.310 < 0.5), speed ratio (0.9912 < 1.10), adaptive vs reverse CE (advantage 0.00196 < 0.005) |
| G6 | PASS | 15/15 | None |

Residual qualification (auxiliary to G6): FAIL. Random MSE 0.008931 does not beat the mean-ties null 0.008895 by 2 percent (cutoff 0.008717).

## Move 1: frozen diagnostics_v21 null suite on v2.2 weights BEFORE any edit (the missing T4 operator)

Ran the unmodified v2.2 binary (sha256 57191f7c...) in `v21-diagnostics` mode with `--v22` against the v2.2 Final_95 wall weights, receipt `Final_95_v22weights_diagnostics.json` (4 s, unguarded, read-only with respect to the v2.2 stage). Weight binding verified two ways: the receipt weights hash equals the v2.2 Final_95 wall weights (cd6f1966...), and `null/compact_model_bpb` 4.846770 equals the v2.2 panel1 BPB to 9 decimals. Baseline decomposition on v2.2 weights: compact_model 4.846770, compact_prior_only 5.378072, so the sphere residual drag was already **-0.531303 BPB (net-positive)** under the learned gate; unigram_residual 5.311834 vs unigram_only 5.481188; shuffled_context 6.919535; **prior_max_w4_logit_delta 0.200870** (the G4 blocker, now quantified); temperature1_w4_kl 0.006462; full_bigram_residual 5.864290 vs full_bigram_only 4.042207.

## Move 2: G4 blocker fix (model.hpp rounding asymmetry + gate logging)

- `contextual_readout`: the skip-1 row is now quantized onto its own G32 step grid (`step2 = half(peak2/7)`, `nearbyint` clamped to [-7,7]) inside the same FP32 straight-through rounding boundary as the previous-byte row, eliminating the `0.5*(latent - grid)` FP32-vs-W4 divergence. The straight-through gradient is unchanged. Self-test `v23.skip1.w4_logit_parity` = 0 mismatches: FP32-latent and W4-attached readout logits are bit-identical.
- The learned gate (slot 23 index 63) is now logged as `residual_gate` in the wall metrics: **0.563173** (the pixel visual_gain is 0.005543). v2.2 left the gate unlogged.
- Result: W4 KL **0.001010 < 0.004727 PASS** (v2.2: 0.005753 FAIL by 0.001026); W4 BPB delta +0.003863 (limit 0.01) PASS; frozen-diagnostics prior_max_w4_logit_delta **0.200870 -> 0.000000**; temperature1_w4_kl 0.006462 -> 0.001985. G4 13/13 PASS.

## Move 3: G5 common-mode final-label extraction + first-failure indices

- `tide_forward` latch rounds now record the per-round first-failure site index (`latch_first`) and, on an all-pass round, the certificate results (`latch_cert`/`latch_gap`); the final-label block reuses those bit-identical results instead of recomputing full certificates for early-exited windows. Self-test `v23.latch.reuse_parity` = 0 mismatches across 256 early-exited fixtures (`v23.latch.reuse_exercised` = 256); certified labels, gaps, depths and all panel4 metrics are unchanged versus recomputation.
- First-failure indices are emitted under `panel4/latch/<panel>/<round>/`. Easy panel (1 hidden site, random position): rounds at depths 2/3/4/5 = 512/395/75/6, all-pass 117/320/69/5, first-failure site-index means 31.2/31.9/24.5/10.0. Hard panel (32 hidden sites 16..47, gate depth 5 only): 512 rounds, 10 all-pass, first-failure mean site index 22.9, i.e. failures cluster at about the 7th hidden site.
- Result: 0 flips, 0 certified flips, 0 bound violations, 0 site bound violations, scan savings 0.2573 PASS, certified fraction 1.0, easy depth 2.932, certified easy scan 2 = 117 PASS (>= 64). Still failing: speed ratio **0.9912 < 1.10**, easy scan 2 = 117 < 128, certified accuracy 0.310 < 0.5, adaptive vs reverse CE advantage 0.00196 < 0.005.
- Honest attribution: the remaining adaptive-only residual is dominated by the latch certificates themselves (about 4,600 full certificate calls this pilot: 512 hard rounds x ~7 sites to first failure plus 988 easy single-site rounds), not by the eliminated final-label duplicates (831 early-exited hidden sites). The C <= 32.30 ms target was NOT reached; the first-failure logging now makes this cost exactly attributable.
- Host load caveat: during the clean pilot the host carried unrelated load (loadavg 4.3-4.6 from an `agy` agent process at ~47 percent CPU since Dec 19, chromium renderers, and a grep over expedition/publish). The v2.2 pilot ran on a quieter host (tidepool 27,461 sites/s then vs 19,365 now; the unchanged AR path also dropped 26,439 -> 24,517 sites/s). Trial medians: full 0.406163 s, adaptive 0.409786 s; fixed-depth timings were non-monotonic under load (fixed/3 0.2648 s < fixed/2 0.2895 s), so the endpoint-slope ms decomposition is unreliable this pilot. One shakedown run in which Final_95 executed while a self-test ran concurrently was discarded and repeated cleanly; it is retained under `preliminary_contended/` for transparency.

## Move 4: O_glob long-range upgrade + frozen decomposition on v2.3 weights

- `model.hpp`: v23-gated radius-4/8 far taps in the spherical residual mixing (`ell`), text lines only, fixed weights 0.0625/0.03125, **zero new parameters** (98,688 scalars / 56,832 B unchanged), reading only diffusion states (never hidden true bytes; observed-site states are true codes exactly as the existing radius-1/2 taps). Exact mirrored backward. Self-tests: `v23.fartap.active` = 1 (states differ from the v2.2 path), `v23.fartap.gradient_y` and `v23.fartap.gradient_encoder` finite-difference error 0. Effective per-scan mixing radius rises from 2 to 8 (about 48 sites over 6 scans vs about 12).
- The gate init was deliberately left at zero (v2.2 behavior): the Move-1 baseline showed the learned gate already made O_glob net-positive on v2.2 weights, so re-initializing at 0.75 was rejected to avoid G4 KL amplification risk.
- Frozen decomposition on the v2.3 weights (bd9f264b..., binding verified against the clean Final_95 wall weights): compact_model 4.777844, compact_prior_only 5.319824, so residual drag **-0.541980 BPB (net-positive, improved from -0.531303 on v2.2 weights)**; unigram_residual 5.319153 vs unigram_only 5.481188; prior_max_w4_logit_delta 0.000000; temperature1_w4_kl 0.001985; noisy four-draw mixture 4.750131; shuffled_context 6.897921.
- Train-val gap controlled: train suffix 4.753385 vs val 4.777844 gives a gap of **0.024459 BPB** (v2.2: 0.163702; v2.1: 0.032010).

## Side-by-side v2.1 -> v2.2 -> v2.3 (primary arms Final_95)

| Metric | v2.1 | v2.2 | v2.3 |
|---|---:|---:|---:|
| G1 / G2 / G3 / G4 / G5 / G6 | P/F/P/P/F/P | P/F/P/F/F/P | F/F/P/P/F/P |
| Conditional BPB (FP32) | 4.751508 | 4.846770 | 4.777844 |
| AR control BPB | 2.433718 | 2.578578 | 2.455890 |
| MDLM control BPB | 5.488131 | 5.582165 | 5.478335 |
| W4 BPB delta | +0.005254 | +0.000315 | +0.003863 |
| W4 KL (nats) | 0.000258 | 0.005753 | 0.001010 |
| Acc16 / Acc32 | 0.130127 / 0.102966 | 0.239746 / 0.143311 | 0.258545 / 0.180420 |
| Live distinct-2 / invalid UTF-8 | 0.959375 / 0 | 0.970313 / 0 | 0.956250 / 0 |
| Input sites/s | 28080.26 | 27461.31 | 19364.95 |
| Overhead / F | 3.187% | 2.755% | 3.158% |
| Updates in 30 s | 828 | 810 | 573 |
| Text targets | 320282 | 720384 | 508032 |
| Easy depth / hard depth | 3.174 / 5.986 | 3.000 / 5.867 | 2.932 / 5.980 |
| Easy at scan 2 (certified) | 10 (10) | 95 (95) | 117 (117) |
| Early exits / certified fraction | 519 / 1.0 | 579 / 1.0 | 521 / 1.0 |
| Certified accuracy | 0.166426 | 0.282383 | 0.309981 |
| Flips / bound violations | 0 / 0 | 0 / 0 | 0 / 0 |
| Speed ratio (full / adaptive) | 0.999114 | 1.015867 | 0.991159 |
| Scan savings | 0.236654 | 0.261068 | 0.257324 |
| Adaptive CE / reverse CE | 5.084746 / 5.088258 | 4.754972 / 4.756209 | 4.723251 / 4.725208 |
| Random MSE | 0.009036 | 0.008895 | 0.008931 |
| Learned gate (slot 23 [63]) | fixed 0.75 | unlogged | 0.563173 |
| Train suffix BPB / train-val gap | 4.719499 / 0.032010 | 4.683068 / 0.163702 | 4.753385 / 0.024459 |
| Residual drag (frozen diagnostics) | +0.070521 | -0.531303 | -0.541980 |
| prior_max_w4_logit_delta (frozen diagnostics) | 0 | 0.200870 | 0.000000 |

Notes: v2.1 and v2.2 rows are from their locked receipts; v2.1 used the fixed 0.75 readout temperature (no learned gate). v2.3 sites/s, updates and the speed ratio were measured under the host load described above; the v2.1/v2.2 pilots ran on a quieter host, so absolute rate comparisons across pilots are not apples-to-apples.

## AR control provenance (no preliminary-run regression)

The AR arm ran with the exact v2.1 final settings and no variant flags; every v2.3 source change is gated behind `variant.v22`/`variant.v23`, so the AR/MDLM code paths are bit-identical to v2.2. The v2.3 AR weights (c842606de021..., 723 updates, BPB 2.455890) match **neither** the v2.1 preliminary AR (9783f3bf..., 780 updates, BPB 2.578578) **nor** the v2.1 final AR (0fd27759..., 754 updates, BPB 2.433718). The v2.2 control had bit-identically reused the preliminary weights; that regression did not recur. The update count is wall-clock dependent (723 updates fit in 30 s under current host load), and the resulting BPB sits between the two v2.1 AR runs, closer to the final one.

## Hygiene compliance

- Zero em dashes in all reports, receipts and code comments (verified by grep over every new and modified file).
- `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` and `[REDACTED_SECRET:private_org_ref]/` were not touched.
- WEIGHTS=0: no `.f32` or `.w4` files under `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` or the `lpi206_ml_campaign` scratch (enforced in verify_v23.py); all run outputs, weights and receipts live under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v23_pilot/`. Pre-existing unrelated `.f32` fixtures under `expedition/scratch/portals/lxe/dsx/` predate this task and were not touched.
- Guard scope per task instruction: only the three 30 s-per-arm controlled pilot invocations were wrapped; the self-test and both diagnostics runs were unguarded.

## Reproducibility

- Binary sha256 45cc517ca1ffc646a4c94516ebe0c22e9db17b8ead40dbdcbf03ddfb034fd9e4 (`tidepool_v23_final`, matches `build_final.sha256` and the self-test input binding); warning-free `-Wall -Wextra` build in 36 s with the locked flags (`-std=c++20 -O3 -march=native -mavx512f -pthread -fopenmp -fno-fast-math -ffp-contract=off`).
- Guarded self-test 79/79 PASS (68 inherited checks plus 11 new v23 checks), including `v23.w4.parity_16` = 16/16, `v23.skip1.w4_logit_parity` = 0, `v23.latch.reuse_parity` = 0, exact far-tap finite-difference gradients; params 98,688, payload 56,832 B unchanged.
- Aggregate receipt `STAGE3B_TIDEPOOL_RECEIPT_S23901_V23_PILOT.json` (schema `lpi239.stage3b.tidepool.v23.pilot`) sha256 c18cfaecf8c5bd519b3dfd74d33fe2906f74253da904557bc1d7fd162d6dffd2, reconstructed identically by `verify_v23.py` under all three interpreter modes (-I -B, -I -O -B, -I -B -W error). The `diagnostics` field (empty in v2.2) now embeds both frozen decompositions with before/after deltas.
- Wall clock: baseline diagnostics 4 s; build 36 s; self-test about 8 s; clean three-arm pilot 136 s; v2.3 diagnostics about 47 s; aggregate and verification about 20 s. One contended shakedown pilot (about 130 s) was discarded and repeated. All guarded invocations completed inside the 360 s guard timeout.
- The workspace has no Git metadata and no push was made.

## Verdict and next peel

NO_GO_WITH_NEXT_PEEL. Verified wins this pilot: G4 PASS (W4 KL 0.001010, prior W4 logit delta exactly 0), val BPB 4.777844 (better than v2.2 4.846770), train-val gap 0.024459 BPB (v2.2: 0.163702), O_glob residual drag -0.541980 BPB net-positive on held-out val, 0 flips with scan savings and certified fraction passing, and the missing T4 operator (frozen diagnostics on v2.2 weights) now executed with before/after attribution. Still failing: G2 (BPB 4.778 vs the 2.706 controls limit; Acc32 0.180 < 0.2 floor; this is the 30 s budget gap, unchanged in kind from v2.1/v2.2), G1 rate/AR 0.790 < 1 (host load plus far-tap scan cost), G5 (speed ratio 0.9912 < 1.10 under host load; easy scan 2 117 < 128; certified accuracy 0.310 < 0.5; CE advantage 0.00196 < 0.005), and the residual qualification (random MSE 0.008931 vs the 0.008717 cutoff). Next peel, ranked: (1) cut the latch certificate cost that now dominates the adaptive-only residual (the first-failure logs show hard-panel failures cluster at low site indices; candidate fixes are failure-ordered latch checks or a vectorized certificate readout) and re-measure G5 on an idle host; (2) recover tidepool training throughput lost to the far taps (G1 rate/AR) before any further architecture growth; (3) G2 remains a 30 s budget calibration question, not a metric mismatch. The 220-second locked run stays withheld.
