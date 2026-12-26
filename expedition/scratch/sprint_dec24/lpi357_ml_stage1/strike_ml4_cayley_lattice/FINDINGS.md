# Strike ML-4 · SOP-25
**Both gates FALSIFIED.** Keep both operators out of production. Package only a benchmark and regression tests for `Moissanite-Labs/quant`.
Offline CPU, seeds 101/202/303/404/505, BF16 weights, FP64 math, symmetric RTN, one FP16 scale per 64 codes. Pairs below are W3/W4.
`results_ml4.json` gives all 22 slice hashes, pinned snapshots, byte ranges, per-seed scores and nulls. All shared ML-2A metrics and overlapping ML-2B MSE and bit counts reproduced.

## KG-ML4A · FALSIFIED
32 full rows starting at 30/18/39/89/78, 256 held-out probes per law. Each width uses one frozen full Haar draw. Gemma 6144 is supplemental.
C1 beat Block-64 on ≥2 widths in 5/5 seeds and padded FWHT in 0/5. C2 beat both in 5/5 on Gemma 1536 and Dory 3072. Maximum real C1/C2 Gram defects were 3.11238e−14/3.35640e−15.

| C2 mean paired ratios | MSE vs RTN | Gaussian L2 vs RTN | t₄ L2 vs RTN | MSE vs padded | MSE vs Block-64 |
|---|---|---|---|---|---|
| Gemma L0 q, 1536 | .470904/.473070 | .683694/.690016 | .686541/.687291 | .661458/.666804 | .493170/.497013 |
| Inkling L0 gate, 2304 | .689820/.689404 | .837214/.826548 | .837088/.834052 | 1.370761/1.373588 | .774428/.773593 |
| Dory L1 up, 3072 | .477182/.479326 | .693386/.690922 | .688282/.697120 | .629647/.639195 | .471223/.475955 |
| Gemma L0 down, 6144 | .534582/.535791 | .731762/.727456 | .728402/.727143 | .820864/.826384 | .622464/.628410 |

SOP-25 · Inkling blocks promotion. A 31% MSE cut predicts only ~17% L2 gain under isotropic probes. Its C2 mean squared group peak fell from .00338046 to .00233045. The scrambled columns retained similar MSE ratios of .690593/.688042.
Padding 2304→4096 costs 13312/17408 vs 7488/9792 bits per row. Zero-cost absorption requires compatible neighboring linear maps. These slice tests establish no end-to-end speedup.

## KG-ML4B · FALSIFIED
Inkling L0 gate 128×2304, F32 bias, sigmoid top-8, rank 16, 256 calibration and 256 independent held-out probes. Up to 32 distinct ±1 edits or 16 same-group swaps per row. Frozen scales, 958464/1253376 grid bits, zero added bits.
Held flips were .69375/.384375 for RTN and .63125/.346875 for Controlled Implosion (CI). ML-2A projected hinge .03633709/.01557930 reproduced.
- CI + R1 cut the hinge by 82.4441%/82.6666% to .00637932/.00270042. Flips .63046875/.3484375, cuts 9.1216%/9.3496% vs RTN and 1.2240%/1.7621% vs matched random edits.
- CI + R2 cut the hinge by 81.5745%/81.7289% to .00669531/.00284651. Flips .640625/.33671875, cuts 7.6577%/12.3984% vs RTN and 0%/5.8952% vs matched random edits.
Each repair from each start met the hinge target and passed the joint flip test in 0/5 seeds at both bit depths. Scrambled-basis flip ranges overlapped all four repairs (CI + R1 null .634375/.34921875). Scrambled-probe ranges were separate.
CI + R1 perpendicular Frobenius ratios 1.028237/1.031456 and KL 1.059345/1.063390. CI + R2 gave 1.032725/1.035525 and 1.068918/1.072865. All perpendicular KL ratios exceeded 1.05.
SOP-25 · Before repair, perpendicular directions already accounted for 99.4143%/99.4132% of CI held-out logit error energy summed over the two components. Shrinking the hinge left that dominant error and increased perpendicular KL.

**R4 PASS** · 54.698/53.658/53.015 s for `-I -B`, `-I -O -B`, `-I -B -W error`. Peak 1565392 KiB. Byte-identical JSON and stdout, zero stderr, warnings or bare asserts.
SHA-256 for JSON `878b1cd05004023de3f69ebf2d4e7996e976d5a3acd4a5e025471b71be5def85` and stdout `c0d4c5e53c5c0b3be1608c560d952e737dfe92393cabca6e2c24742188060d7c`.
