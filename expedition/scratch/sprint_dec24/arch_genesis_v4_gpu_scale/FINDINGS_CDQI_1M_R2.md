# CDQI 1M R2 — KILL (5/9 gates passed)
Passed ane, causal, mechanisms, shuffled_null, w4. Failed advantage, baseline_fit, resource, wd.
Seeds 370 / 371. Fit is the first full ≥90% non-state panel at 128, confirmed on consecutive panels. RoPE and ALiBi missed at 8,192 steps (16,777,216 tokens), so their scores are diagnostic.
Exact accuracy pairs give non-state numerator out of 2,304 · four-task numerator out of 6,144. Only 128 was used for selection.

| Arm | First step · tokens · ratio to CDQI | 128 | 512 | 1024 | 2048 |
| --- | --- | --- | --- | --- | --- |
| cdqi | 960 · 1,966,080 · 1.000× / 832 · 1,703,936 · 1.000× | 2301 · 4980 / 2296 · 4967 | 2287 · 4946 / 2298 · 4950 | 2290 · 4928 / 2304 · 4968 | 2263 · 4955 / 2297 · 4981 |
| qwen4_hd | 2304 · 4,718,592 · 2.400× / 5504 · 11,272,192 · 6.615× | 2117 · 4594 / 2095 · 4547 | 2125 · 4619 / 2033 · 4432 | 2086 · 4586 / 1914 · 4167 | 2043 · 4488 / 1832 · 4081 |
| no_csot | 832 · 1,703,936 · 0.867× / 960 · 1,966,080 · 1.154× | 2187 · 4731 / 2180 · 4702 | 2181 · 4731 / 2038 · 4427 | 2151 · 4749 / 1859 · 4033 | 2049 · 4443 / 1789 · 3953 |
| no_delay | 2496 · 5,111,808 · 2.600× / 1856 · 3,801,088 · 2.231× | 2081 · 4537 / 2247 · 4941 | 2061 · 4506 / 2236 · 4856 | 2124 · 4680 / 2243 · 4939 | 2076 · 4530 / 2235 · 4815 |
| llama_rope | miss / miss | 248 · 856 / 298 · 959 | 169 · 707 / 215 · 790 | 73 · 563 / 104 · 541 | 62 · 526 / 68 · 541 |
| alibi | miss / miss | 227 · 823 / 224 · 814 | 206 · 781 / 163 · 686 | 152 · 721 / 118 · 569 | 100 · 602 / 93 · 591 |

At 2048 Qwen retained 92.97% / 89.32% induction and 88.67% / 79.51% non-state. CDQI reached 98.22% / 99.70% non-state. Qwen required 2.40× / 6.62× as many tokens to fit. CDQI’s four-task leads of 7.60 / 14.65 pp missed the 10 pp requirement on seed 370.
At 2048 CDQI scored 98.83% / 100% on overwrite against 66.80% / 33.59% without CSOT. Qwen was stronger than the no-CSOT control on overwrite in both seeds.
Q15.16 shows injected down-projection stress overflows out of 640 rows and peak absolute value in raw Q16 units (divide by 65,536). PTQ shows dense minus quantized four-task accuracy in pp. Negative values are gains.

| Arm | Rows · peak Q16 | 128 W4-H64 · IH-4 | 2048 W4-H64 · IH-4 | PCA WD 1024 | PCA WD 4096 |
| --- | --- | --- | --- | --- | --- |
| cdqi | 0 · 1099147 / 0 · 2326812 | -0.6836 · -0.0488 / -0.0488 · +0.0000 | +0.0488 · -0.0326 / -1.0417 · +0.1465 | 33439/40960 (81.638%) · 0.507× / 34892/40960 (85.186%) · 0.513× | 155471/163840 (94.892%) · 0.506× / 156918/163840 (95.775%) · 0.503× |
| qwen4_hd | 186 · 58787605512 / 184 · 97920244638 | +4.0690 · +0.3906 / +3.0273 · +1.7578 | +5.8268 · +1.1719 / +4.6875 · +1.5299 | 1088/8192 (13.281%) · 0.762× / 1286/8192 (15.698%) · 0.755× | 815/32768 (2.487%) · 0.778× / 6228/32768 (19.006%) · 0.767× |
| no_csot | 0 · 869648 / 0 · 2069073 | +0.1465 · +0.2116 / -0.0814 · +0.1628 | -0.4395 · -0.9766 / -0.0977 · -0.1465 | — | — |
| no_delay | 0 · 1545693 / 0 · 1925572 | +0.7324 · +0.1139 / +0.2767 · +0.6836 | +0.4232 · +0.2930 / -0.3255 · -0.4069 | — | — |
| llama_rope | 111 · 14001780704 / 73 · 13835784892 | +0.0977 · +0.3255 / -0.1953 · -0.7487 | +0.0000 · +0.0000 / +1.3835 · -0.1790 | 7377/40960 (18.010%) · 0.390× / 4439/40960 (10.837%) · 0.389× | 6339/163840 (3.869%) · 0.383× / 2622/163840 (1.600%) · 0.384× |
| alibi | 98 · 22617019689 / 162 · 21549222995 | -0.5046 · -0.1628 / -0.6673 · -0.3418 | +0.1302 · +0.0488 / +1.4811 · +0.8789 | 28917/40960 (70.598%) · 0.268× / 31447/40960 (76.775%) · 0.268× | 137334/163840 (83.822%) · 0.267× / 139759/163840 (85.302%) · 0.269× |

Key-only PCA WD-CSD on primary arms, 32 queries per seed and prefix. Pruned clusters and dense/sparse time exclude index build. Across 512 queries, 0 bound violations, 2 argmax flips (both ALiBi 370 at 1024), max logit error 0.2188917.
CDQI pruned more than Qwen but decoded more slowly than dense. It avoided Qwen’s injected stress overflows and had smaller 2048 drops for both PTQ methods on both seeds. Stress does not establish runtime overflow.
Selected training and evaluation NVML readings were 26.90709 Wh, 67.824 W, 1452.94 MiB peak, 2 MiB maximum post-exit. UNCONTROLLED_LAPTOP_NOT_CLAIMED.
ALiBi 370 retained 512 bytes before training exit. No retraining. The Qwen receipts were reused with separate quantized-only 128 predictions. Four tuning checkpoints are outside the selected twelve.
R4 matched in three modes, zero bare assertions. SUMMARY_R2.json SHA-256 `59b498e42f4fd7d1057ae57be8f341d038de9fcbff6ead5b0c0bb69aaae4cd11`. Verified with `sha256sum -c SHA256SUMS_R2` in gpu_run_r2.
