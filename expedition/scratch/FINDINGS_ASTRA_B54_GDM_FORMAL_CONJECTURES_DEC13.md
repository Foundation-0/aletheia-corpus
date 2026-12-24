# Exact certificates for Dittert, Conway, Butson and Golay

[PR 96](https://github.com/Foundation-0/math0/pull/96) · signed-off commit `c8e53e5f4c415195afbda88ff099244b7b5949e8`
Branch `feat/exact-formal-conjectures-dittert-srg-golay` · 18 added files, 2,043 lines, 0 deletions.
N0 covers prior results. N1 covers local certificates and numerical witnesses. No N2 or global conjecture claim.

- Dittert orders 3/4/5, radii 2⁻¹⁴/2⁻¹⁶/2⁻¹⁸. Six boxes, centre Hessian > I/32 on the active spaces, maximum contraction 34875/65536.
- Sharp gaps on the one-zero face boxes are 1/36, 13/2592 and 1473/1280000. Order three has a flat ridge. Inward transfers up to one radius retain positive defect.
- At step 2⁻³⁰ the uniform order-three loss 2⁻⁵⁹/3 becomes a binary64 gain of 2⁻⁵². Orders four and five tie.
- Conway spectrum 14¹, 3⁵⁴, (−4)⁴⁴ and 231 triangles. Eight of 19 two-cell and one of 260 equal three-cell quotients survive. No realisability claim.
- Binary64 hides the root −4−2⁻⁵³ and a negative Schur test. Seidel switching gives degrees 56/35/35.
- Eight unpadded FFT bins miss lags +2 and −2, energy 8. Two squares exclude 6,14,22,24,28,30. Length 18 passes but fails the leading coefficient test modulo 3.
- At q=2⁵⁶ the Gram residual passes 2⁻⁵⁰ despite field norm 2. BH(15,3) fails the odd 5-adic valuation test.

All three isolated Python modes and both C11 builds matched. Independent replays and corruption controls passed. ASan and UBSan were clean.
Concatenated JSON SHA-256 `2c103a5152e35f3e71eb9e5a00ab6237074ea523b6fba32eabca586e03c60b1e`.
Optimised C checked 6,912,000 cases per kernel. Rates were 167,415,458 order-five gaps/s, 394,046,073 triples/s and 17,998,552 full length-18 energies/s.
Lean 4.36.0, Init only, 22/22 theorems with [] including two private helpers. Each named leanchecker --fresh returned 0.
Final peak RSS was 202,716 KiB for lean and 183,820 KiB for fresh replay. Earlier exploratory --help and full-Init probes exceeded the memory budget and were stopped or replaced.
Lean certifies the arithmetic. The README supplies the analytic and combinatorial reductions.
Single gh pr checks snapshot returned 8 with all 21 jobs pending. No polling.
