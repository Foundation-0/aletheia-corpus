# VERDICT: KEEP_V1

The predicted transfer failed. Damped Jacobi at 0.85 (J85) lowered local projection error in every layer and improved reference PPL on all three tests. It moved the next-token distribution farther from BF16 on every split. J85 beat A on 24/24 windows and v1 on 7/24. No second-pass arm beat v1 on mean KL for any split.

The frozen winner was J85. Its KL reduction from A changed by -2.10410 / -6.28220 / -2.19748 percentage points versus v1. Total reductions were 28.99556 / 22.05841 / 17.62894%. The [decision](deliverable/results/decision.json) records failures on hyper-validation KL, test KL and window wins.

## Prediction and selection

All triples follow Wiki 2K, GSM8K and ARC-Challenge. The change in KL reduction for full-step Jacobi (M2) was -5.65632 / -12.02138 / -7.90944 pp against the predicted +4.5 to +7, +4 to +6 and +3 to +5. The drop in R for M2 was +0.6644 / -0.4895 / -0.2454 against a prediction of at least 1.5. BEST reduced R by +1.0071 / +0.4232 / +1.3601.

BF16 revision `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`. The v1 source is verification_receipt.json. The original fit had no separate hyper set. The [protocol](deliverable/PROTOCOL.md) uses the first 48 mixed windows for scales, all 64 for norm CV, eight rows outside the mixed fit for hyper-validation and all 32 reserved windows for selection. No shared token 8-grams or 64-character spans with any test source.

| Arm | Hyper KL | Hyper PPL | Selection KL | Selection PPL | KL + 0.05 NLL |
| --- | --- | --- | --- | --- | --- |
| A | 0.0388422522 | 11.8314192368 | 0.0411900061 | 10.6963589769 | 0.1596851761 |
| v1 | 0.0270135856 | 11.5964298439 | 0.0294214001 | 10.5098195263 | 0.1470369007 |
| M2 | 0.0311058698 | 11.6441339924 | 0.0316612704 | 10.4988793109 | 0.1492246964 |
| J85 | 0.0289597192 | 11.5994217945 | 0.0300261397 | 10.4823236993 | 0.1475106588 |
| J90 | 0.0299035001 | 11.6062967205 | 0.0307495729 | 10.4869016036 | 0.1482559235 |
| G90 | 0.0306512897 | 11.6459164108 | 0.0312240727 | 10.5002032122 | 0.1487938033 |
| G100 | 0.0320533262 | 11.6471611334 | 0.0324741175 | 10.5106948721 | 0.1500937824 |
| Refit | 0.0284037215 | 11.6963289864 | 0.0295942398 | 10.5437409301 | 0.1473708601 |

Hyper KL selected M2_damp = J85 and GS_S1 = G90. The selection objective preferred J85 among eligible scales with priority for PPL no worse than v1. Refit applied diagonal proposal 9 to that parent. It improved the objective but raised PPL, so J85 stayed BEST.

The [freeze](deliverable/results/freeze.sha256) preceded test access. Its SHA-256 is `f5344f988bce34c16b2f5e6454dd5799459706faa0d7437e440ded7ea5db426a`.

Jacobi (J) and Gauss-Seidel (G) used the same 12 ridge settings and local BF16 weights on student inputs. The suffix is the step percentage. Every fitted arm started from v1, retaining its norm unless refitted.

## Test results

Each split has 8 × 256 targets. Wins count strict lower window KL out of eight. R is the increase in reflected KL from A divided by the absolute fitted change. The maximum absolute control error across KL, PPL and top 1 was 0. The v1 logit hashes matched on all splits.

| Arm | Forward KL | Reference PPL | Top 1 % | Wins A | Wins v1 | R |
| --- | --- | --- | --- | --- | --- | --- |
| BF16 | 0.0000000000 / 0.0000000000 / 0.0000000000 | 20.5191313427 / 5.2101636606 / 9.3638159946 | 100.000 / 100.000 / 100.000 | 8 / 8 / 8 | 8 / 8 / 8 | n/a |
| A | 0.0519495123 / 0.0394308493 / 0.0318220758 | 21.0163328962 / 5.1308737242 / 9.3441362773 | 87.988 / 93.359 / 91.650 | 0 / 0 / 0 | 0 / 0 / 0 | n/a |
| v1 | 0.0357933911 / 0.0282559062 / 0.0255128979 | 20.9537134713 / 5.1321362799 / 9.2530403938 | 89.795 / 94.043 / 92.773 | 8 / 8 / 8 | 0 / 0 / 0 | 4.0452 / 3.4793 / 5.2766 |
| M2 | 0.0387318210 / 0.0329960382 / 0.0280298444 | 20.5479675431 / 5.0843641677 / 9.2258543865 | 88.428 / 93.896 / 92.285 | 8 / 8 / 8 | 0 / 0 / 1 | 3.3807 / 3.9689 / 5.5219 |
| J85 | 0.0368864618 / 0.0307330298 / 0.0262121812 | 20.5785190384 / 5.0979616984 / 9.2380272227 | 89.307 / 94.189 / 92.871 | 8 / 8 / 8 | 3 / 1 / 3 | 3.0381 / 3.0561 / 3.9165 |
| J90 | 0.0375332431 / 0.0325022423 / 0.0270087008 | 20.5684125472 / 5.0884363195 / 9.2371672175 | 88.818 / 94.287 / 92.871 | 8 / 8 / 8 | 0 / 0 / 1 | 3.1539 / 3.7901 / 4.4767 |
| G90 | 0.0385534770 / 0.0325788172 / 0.0274831669 | 20.5634835677 / 5.0951063105 / 9.2489872641 | 89.111 / 94.189 / 92.480 | 8 / 8 / 8 | 0 / 0 / 1 | 3.3831 / 3.8379 / 4.9389 |
| G100 | 0.0400889294 / 0.0339482833 / 0.0286457160 | 20.5354461308 / 5.0957502224 / 9.2421496432 | 88.770 / 93.604 / 92.432 | 8 / 8 / 8 | 0 / 0 / 0 | 3.7123 / 4.6662 / 6.4863 |
| Refit | 0.0360099953 / 0.0308226277 / 0.0258303258 | 20.8229246488 / 5.1211106934 / 9.2881079810 | 89.160 / 94.238 / 92.529 | 8 / 8 / 8 | 4 / 1 / 3 | 2.8271 / 3.0269 / 3.6630 |

BEST minus v1 PPL was -0.3751944330 / -0.0341745815 / -0.0150131711. One-sided exact sign-flip p-values for increased window NLL were 1.00000000 / 0.98046875 / 0.62500000. Eight windows limit power. J85 also beat A on PPL in every split.

| Reflection | KL | PPL | Wins A | Rounded scales | Rounded norm entries |
| --- | --- | --- | --- | --- | --- |
| N_v1 | 0.117304031 / 0.078312334 / 0.065112860 | 21.890422 / 5.225315 / 9.590444 | 0 / 0 / 0 | 466782 | 44 |
| N_M2 | 0.096635102 / 0.064969696 / 0.052762587 | 22.020395 / 5.239254 / 9.544522 | 0 / 0 / 0 | 0 | 44 |
| N_J85 | 0.097713101 / 0.066012591 / 0.053793155 | 21.969365 / 5.241865 / 9.558687 | 0 / 0 / 0 | 0 | 44 |
| N_J90 | 0.097417204 / 0.065690953 / 0.053370293 | 22.003201 / 5.228893 / 9.540617 | 0 / 0 / 0 | 0 | 44 |
| N_G90 | 0.097269276 / 0.065728080 / 0.053251616 | 21.980355 / 5.235254 / 9.547289 | 0 / 0 / 0 | 0 | 44 |
| N_G100 | 0.095979982 / 0.065013379 / 0.052424765 | 21.986684 / 5.237886 / 9.549936 | 0 / 0 / 0 | 0 | 44 |
| N_Refit | 0.097011594 / 0.065486657 / 0.053769622 | 21.709630 / 5.207781 / 9.504113 | 0 / 0 / 0 | 0 | 29 |

The nulls won 0/168 comparisons against A. Reflections use 2A minus the entire fitted state, including the norm. Original v1 scale mirrors needed up to 6.10351562e-05 of rounding. The second-pass scales reflect exactly. BF16 norm mirrors round once.

Greedy columns count exact 16-token continuations and matching token positions against BF16 after a 32-token prefix. They measure agreement with the teacher.

| Arm | GSM8K | ARC-C |
| --- | --- | --- |
| A | 1/8, 70/128 | 2/8, 60/128 |
| v1 | 3/8, 77/128 | 3/8, 69/128 |
| J85 | 3/8, 80/128 | 2/8, 65/128 |

## Drift and mechanism

Dory uses Gated DeltaProduct linear attention (GDP), full attention and MLPs. It has no Mamba block. The 202 LUT4 matrices have 202 distinct tables. Another 29 mixer matrices use INT8. A shared 16-entry overwrite is inapplicable. GS commits one physical layer at a time with four fixed loop entries and replays the updated loop before the tail.

| Layers | Count | A drift % | v1 drift % | BEST drift % | M2 SSE gain % | BEST SSE gain % | Layers won |
| --- | --- | --- | --- | --- | --- | --- | --- |
| GDP | 23 | 13.9809 / 15.2429 / 13.0707 | 11.0695 / 12.3948 / 10.8562 | 11.4380 / 13.1135 / 11.3360 | 11.4933 / 10.6938 / 10.3701 | 10.9827 / 10.2367 / 9.9494 | 23 / 23 / 23 |
| Full attention | 6 | 15.0661 / 16.3228 / 14.0966 | 11.3192 / 12.7497 / 11.0399 | 12.1807 / 13.9678 / 12.0443 | 18.7925 / 17.1584 / 16.1916 | 18.1698 / 16.5896 / 15.6757 | 6 / 6 / 6 |
| MLP | 23 | 14.8077 / 15.9738 / 13.7571 | 11.6707 / 12.9184 / 11.3921 | 12.1996 / 13.7918 / 12.0115 | 25.8314 / 23.1922 / 23.1465 | 24.7445 / 22.2851 / 22.2778 | 23 / 23 / 23 |
| Shared GDP | 11 | 18.6832 / 21.0922 / 17.7048 | 14.9136 / 17.3879 / 14.8246 | 15.1548 / 18.1228 / 15.1886 | 14.7926 / 13.6342 / 13.1949 | 14.1427 / 13.0381 / 12.6457 | 11 / 11 / 11 |
| Outer GDP | 12 | 9.6704 / 9.8810 / 8.8227 | 7.5458 / 7.8178 / 7.2184 | 8.0309 / 8.5216 / 7.8044 | 2.8511 / 2.0109 / 1.8991 | 2.7057 / 1.9640 / 1.8636 | 12 / 12 / 12 |

Drift is mean layer output relative RMS error to BF16, averaging visits within layer. SSE gain measures the decrease in pooled local squared error from v1 on common v1 inputs. Wins count physical layers with lower local SSE. The last two rows partition GDP. [Per-layer data](deliverable/results/drift.json) include all 124 visits.

MLPs had the largest local gains on all three tests. Shared GDP layers improved more than outer GDP layers. Every family had higher accumulated drift than v1. The common-input test measures each projection in isolation and cannot assign the KL regression to a specific layer.

At matched steps Jacobi beat GS on all three test KLs at both 0.90 and 1.00. Both GS sweeps chose identical penalties. Only the last MLP up projection differed from Jacobi. The original mixed fit used teacher activations and residual targets. Replacing those targets with local ones may remove compensation for upstream errors. This experiment does not isolate that cause.

## Disk and decode

The scratch shard had 2,949,579,424 bytes, 1008 keys and 232 changed tensors. All 231 packed matrices matched byte for byte. Only mixer scales and the final norm could change. Extra storage and inference FLOPs were both zero. Cold logit hashes and KL matched on all 6,144 targets. Shard SHA-256 `8f964fab0651fc5b323740cd9b637219dd72570f77c6cf2969e55e769ce9ef13`.

| Pair | Arm | tok/s | W | J/tok | tok/J | Wh/run | Peak allocated MiB | Board peak MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 36.9205721 | 62.3751316 | 1.6978720 | 0.5889726 | 0.0301844 | 2992.4907227 | 3529.1875000 |
| 1 | BEST | 36.8177241 | 71.6636377 | 1.9465119 | 0.5137395 | 0.0346047 | 2992.4907227 | 3529.1875000 |
| 2 | BEST | 36.7834233 | 72.3104372 | 1.9659096 | 0.5086704 | 0.0349495 | 2992.4907227 | 3529.1875000 |
| 2 | A | 36.7273739 | 72.5593235 | 1.9756879 | 0.5061528 | 0.0351233 | 2992.4907227 | 3529.1875000 |
| 3 | A | 36.7485579 | 71.5363656 | 1.9467087 | 0.5136875 | 0.0346082 | 2992.4907227 | 3529.1875000 |
| 3 | BEST | 36.7632328 | 72.0651896 | 1.9603196 | 0.5101209 | 0.0348501 | 2992.4907227 | 3529.1875000 |

Paired retention was 99.7214 / 100.1526 / 100.0399%, median 100.0399%. Median A and BEST rates were 36.74856 and 36.78342 tok/s. The [raw trials](deliverable/results/decode.json) include nvml_avg_power_w, energy_j_per_tok, energy_tok_per_j and energy_wh_run.

NVML sampled board power on the RTX 3080 Laptop GPU at about 100 Hz over 64 timed cached steps after eight warmups. CPU, RAM and display are excluded. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

All 12 guarded stages ended with zero live allocations and at most 2 MiB after exit. Peak allocation was 6042.122 MiB. CPU replay passed in normal, optimised and warnings-as-errors modes. Strict README checks with duplicate detection returned 0/0. The [deliverable](deliverable/README.md) has no weights, caches, host paths or internal IDs.

Deliverable SHA256SUMS SHA-256 `c3315ab8a0e2c883c5f9df9f02d7721bf3c07fbc53042837bdb0df81afa9fc3e` (54 files verified, zero strays).
No v2 release staged. The v1 snapshot was unchanged. No upload, push or PR.
