# FINDINGS EXP-1: do BBP/PR/k95 predict LUT4 down_proj cliffs? (sealed 2026-12-27)
Scope: 180 W4 matrices Spark-X2.6-4B (36 down_proj) + 154 Nanbeige4.3-3B (22 down_proj); exact float64 unrounded features; 2000-shuffle seeded permutation tests vs tier1 LUT4 SQNR. Receipts: 5 exp1_*.json + EXP1_FULL_DIRECT.log + EXP1_SUPP_DIRECT.log.
Independent read-only re-verification (verify_exp1_receipts.py, venv Python 3.12.16 / numpy 2.5.5, flags -I -B; system python3 lacks numpy): all 44 rho/p pairs, 16 cliff rankings, k95 blocks, rotation invariance (max rel diff 4.5e-15) reproduced bitwise; canonical sha256 00091ca2ee22..., feature-table sha256 d8ec0b613a40..., k95-table sha256 14cdae14ca20... all match logs; R4 receipt: 3 interpreter modes identical, 3444 feature values recomputed, 0 mismatches. ALL CHECKS PASSED.

## Within-down_proj Spearman vs tier1 LUT4 SQNR (rho, p)
| metric | Spark-X2.6-4B (n=36) | Nanbeige4.3-3B (n=22) | gate both models? |
|---|---|---|---|
| BBP s1/s2 (thr 2.2) | +0.016, 0.9255 | +0.091, 0.6707 | no, fails both |
| s1/bulk (thr 2.5) | -0.595, 0.0010 | -0.299, 0.1674 | no, Spark only |
| s1/bulk_tx (s5..s8 edge) | -0.299, 0.0810 | -0.095, 0.6707 | no |
| PR | +0.495, 0.0025 | +0.229, 0.3188 | no, Spark only (rho<0.5) |
| k95 | +0.272, 0.1119 | -0.151, 0.4833 | no, fails both |
| kurtosis | -0.012, 0.9540 | -0.860, 0.0005 | no, Nanbeige only |
| max/rms | +0.170, 0.3193 | -0.230, 0.3068 | no, fails both |
| col max/rms max | +0.090, 0.6082 | +0.074, 0.7496 | no |
| row max/rms max | -0.237, 0.1734 | -0.081, 0.7211 | no |

Preregistered kill gate (|rho|>=0.5 and p<0.01 on BOTH models): FALSIFIED. Null bounds: p floor 1/2001 = 0.00050; within-down null max|rho| 0.51 to 0.77; strongest observed beat 100% of 2000 null shuffles (Spark s1/bulk; Nanbeige kurtosis). Post-hoc, NOT preregistered (hypothesis-generating only): col/row max/rms MEAN pass the gate on both models (Spark -0.640/-0.893, p=0.0005; Nanbeige -0.665/-0.632, p<=0.0025); top1_energy_frac passes Spark only (-0.577, p=0.0005).
## Cliff tensors, rank_desc within down_proj (1 = largest)
Spark L35.down_proj (tier1 17.9736 dB, worst; tier2 22.3666; gain +4.3930): kurtosis 13.768 rank 1/36, row max/rms max 54.63 rank 1/36, max/rms 88.48 rank 2/36, s1/bulk 3.921 rank 7/36, k95 2138 rank 6/36, s1/s2 1.357 rank 16/36, PR 1665 rank 29/36.
Nanbeige L21.down_proj (tier1 19.2994 dB; tier2 22.3640; gain +3.0646): s1/bulk 5.408 rank 1/22, s1/bulk_tx 2.315 rank 1/22, kurtosis 4.471 rank 1/22, max/rms 46.84 rank 2/22, s1/s2 1.572 rank 3/22, k95 2539 rank 5/22, PR 1867 rank 13/22.
BBP s1/s2>=2.2 flags 0/36 Spark and 0/22 Nanbeige down_proj tensors; neither cliff tensor is flagged (Spark 1.357, Nanbeige 1.572, both below 2.2).

## Verdicts
BBP spectral ratios do NOT predict LUT4 down_proj cliffs (gate falsified; threshold never fires). What ranks both cliff tensors top-2 is entry-level outlier structure: kurtosis rank 1 on both, max/rms rank 2 on both, row max/rms max rank 1 (Spark) / 4 (Nanbeige); channel-spike means correlate strongly post-hoc on both models. k95 and PR fail within down_proj on both models (only k95 signal: Nanbeige global -0.404, p=0.0005, a down-vs-other group effect, not within-down ranking).

## tensor-xray 5-decimal BBP rounding: exact discrepancy (emulated on all 334 W4 matrices)
Every value perturbed (n_diff 334/334 per metric) but max relative delta tiny: s1/s2 3.5e-06, s1/bulk 6.7e-06, s1/bulk_tx 3.4e-06, PR at round-2 1.3e-05 (max abs 3.9e-05 ratios, 5.0e-03 PR); spike-threshold flips (s1/s2>=2.2, s1/bulk>=2.5, top1>=0.01) = 0; max Spearman rho shift from rounding = 1.28e-04 (all 16 rounded-vs-unrounded receipt correlations reproduced bitwise). Honest conclusion: numerically harmless on these dense BF16 spectra; the upstream defect is real only when singular values drop below ~5e-6, where synthetic rank-1 deltas flip spike_detected True to False (reproduced, fixed upstream, PR below).

## Upstream bug-fix PR (Task 2)
https://github.com/jacksonjp0311-gif/tensor-xray/pull/1 (OPEN; base main d564988; head ahrazzle:fix/fp8-dequant-bugs; commit 2fb24e0c60cc963cd7d558521d981f21661ea84c). Diffstat: src/tensor_xray/safetensors_xray.py +15/-8, tests/test_fp8_bbp_regressions.py +150/-0.
Fixes: (A) E4M3FN_LUT NameError at safetensors_xray.py:1328 (local FP8, no scale); (B) remote line 265 vs local line 1318 FP8 scale-key mismatch (.scale vs _scale_inv), unified via _fp8_scale_key_candidates; (C) 5-decimal top_svals rounding removed in svd_spectrum_summary (1D/2D) and svd_subspace_summary so compute_bbp_spike_metrics consumes exact values.
Tests: 3 new regression tests FAIL on unfixed main (NameError at :1328; remote unscaled decode 1.0 vs 2.0; assert 0.0 > 0.0 from zeroed sigma_2) and PASS after; full suite 31 passed under -I -B, -I -O -B, -I -B -W error with PYTHONDONTWRITEBYTECODE=1 (28 pre-existing, unchanged). apros gate --dupes --strict: PR body 0 failures / 0 warnings; live read-back live_pr_body.md 0/0.
## Seal
SHA256SUMS_EXP1 (LC_ALL=C sorted) covers exp1_bbp_cliff_check.py, exp1_bbp_supplement.py, the 5 exp1_*.json receipts, EXP1_FULL_DIRECT.log, EXP1_SUPP_DIRECT.log, and this file; this file written first, then hashed; sha256sum -c SHA256SUMS_EXP1: all OK.
