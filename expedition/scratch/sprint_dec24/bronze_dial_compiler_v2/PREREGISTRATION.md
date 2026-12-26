# Preregistration, written 2026-12-26T10:49:49-06:00 before any residual on these sets was computed

frozen_fit.json sha256 `4274254a1c857e8a54befb724a5368ba13602afdc341cf636059338c582a7eef` (it pins model.py, common.py, fit_train.py and both tape files).

**Primary predictor.** Law S with `primary_fit36`: the 36 original fit rows, N in {1,16,64}. The same rows trained the Step-0B planner.
**Secondary.** Law S with `secondary_fit36_plus_depth` (adds the N=64 depth diagnostics). Law T with `law_T_fit36` (three constants, no binary).

| Set | Rows | Status |
|---|---|---|
| H static holdout | 186 probes, N in {24,40,56,80,96,120} | Not used in any fit. **Not blind to the author**: the raw medians were printed on screen and Step 0B's findings on them were read before the law was designed. |
| W sweep | arm `sweep` kernels outside the training and H sets | **Confirmatory.** Only N=64 and four N=16 rows had been seen. N=64 is reported separately. |
| F fence holdout | 186 probes, same N as H, full drains | Raw medians seen, no residuals. |
| I isolation | 182 kernels, N=72..84, other read and sink widths | Summary table seen for N=80 and for full width. |

**Gates.** G1: H median absolute relative error < 2.0 %. G2: 0 reversals on H (prediction strictly faster at equal N and B, measurement more than 3 % slower).
G3: W (N != 64) median < 2.0 % and 0 reversals over the three orders of each (N,B) cell. Denominator is measured time, as in Step 0B.
**Nulls.** 2,000 label permutations of the measurements, within equal N, and within equal (N,B). Seed 20261226.
**Leave one N out.** Refit Law S from the frozen start on the other N of all 222 static probes. Descriptive, not a gate.
No refit after opening. Failures are reported as failures.
